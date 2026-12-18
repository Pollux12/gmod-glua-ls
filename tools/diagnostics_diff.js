// Diffs two `glua_check -f json` outputs by file-relative diagnostics.
// usage: node tools/diagnostics_diff.js reference.json current.json [limit]
//        node tools/diagnostics_diff.js --json reference.json current.json [limit]
// The default exits 1 when they differ. --json exits 2 for invalid input or IO.
// Files are matched by path relative to the workspace root each file names, so outputs of copies compare.
'use strict';

const fs = require('fs');

const SEVERITY = { 1: 'error', 2: 'warning', 3: 'info', 4: 'hint' };

function invalid(file, message) {
    throw new Error(`${file}: ${message}`);
}

function position(value, file, label) {
    if (!value || !Number.isInteger(value.line) || !Number.isInteger(value.character)
        || value.line < 0 || value.character < 0) {
        invalid(file, `invalid ${label} position`);
    }
}

function inspect(file) {
    let entries;
    try {
        entries = JSON.parse(fs.readFileSync(file, 'utf8'));
    } catch (error) {
        throw new Error(`${file}: ${error.message}`);
    }
    if (!Array.isArray(entries)) invalid(file, 'expected an array of file results');
    const paths = entries.map((entry, i) => {
        if (!entry || typeof entry !== 'object' || Array.isArray(entry)
            || typeof entry.file !== 'string' || entry.file.length === 0
            || !Array.isArray(entry.diagnostics)) {
            invalid(file, `invalid file result at index ${i}`);
        }
        return entry.file.replace(/\\/g, '/');
    });
    // The longest common directory prefix is the workspace root.
    let root = paths.length ? paths[0].slice(0, paths[0].lastIndexOf('/') + 1) : '';
    for (const p of paths) {
        while (root && !p.startsWith(root)) {
            const slash = root.lastIndexOf('/', root.length - 2);
            const parent = slash < 0 ? '' : root.slice(0, slash + 1);
            root = parent === root ? '' : parent;
        }
    }
    const byFile = new Map();
    let errors = 0;
    entries.forEach((entry, i) => {
        const keys = entry.diagnostics.map((d, j) => {
            if (!d || typeof d !== 'object' || Array.isArray(d) || !d.range
                || typeof d.message !== 'string') {
                invalid(file, `invalid diagnostic at file index ${i}, diagnostic index ${j}`);
            }
            const { start, end } = d.range;
            position(start, file, `start at file index ${i}, diagnostic index ${j}`);
            position(end, file, `end at file index ${i}, diagnostic index ${j}`);
            if (end.line < start.line || (end.line === start.line && end.character < start.character)) {
                invalid(file, `reversed range at file index ${i}, diagnostic index ${j}`);
            }
            if (d.code !== undefined && d.code !== null
                && typeof d.code !== 'string' && typeof d.code !== 'number') {
                invalid(file, `invalid code at file index ${i}, diagnostic index ${j}`);
            }
            if (d.severity !== undefined && d.severity !== null
                && (!Number.isInteger(d.severity) || d.severity < 1 || d.severity > 4)) {
                invalid(file, `invalid severity at file index ${i}, diagnostic index ${j}`);
            }
            if (d.severity === 1) errors++;
            const range = `${start.line + 1}:${start.character + 1}-${end.line + 1}:${end.character + 1}`;
            return `${range} ${SEVERITY[d.severity] ?? d.severity} [${d.code}] ${String(d.message).replace(/[\r\n]+/g, ' ')}`;
        });
        byFile.set(paths[i].slice(root.length), keys);
    });
    return { byFile, errors };
}

function load(file) {
    return inspect(file).byFile;
}

function compare(reference, current, limit = '40') {
    const a = load(reference);
    const b = load(current);
    const lines = [];
    let added = 0;
    let removed = 0;
    for (const file of [...new Set([...a.keys(), ...b.keys()])].sort()) {
        const count = (keys) => (keys || []).reduce((m, k) => m.set(k, (m.get(k) || 0) + 1), new Map());
        const ca = count(a.get(file));
        const cb = count(b.get(file));
        for (const [k, n] of ca) {
            const missing = Math.max(0, n - (cb.get(k) || 0));
            removed += missing;
            for (let i = 0; i < missing; i++) lines.push(`- ${file}:${k}`);
        }
        for (const [k, n] of cb) {
            const extra = Math.max(0, n - (ca.get(k) || 0));
            added += extra;
            for (let i = 0; i < extra; i++) lines.push(`+ ${file}:${k}`);
        }
    }
    return {
        status: lines.length === 0 ? 'identical' : 'different',
        added,
        removed,
        differences: lines.length,
        lines: lines.slice(0, Number(limit)),
    };
}

function run(argv, json) {
    const args = json ? argv.slice(1) : argv;
    const [reference, current, limit = '40'] = args;
    if (!reference || !current) throw new Error('usage: diagnostics_diff.js [--json] reference.json current.json [limit]');
    const result = compare(reference, current, limit);
    if (json) {
        console.log(JSON.stringify(result));
    } else {
        console.log(result.status === 'identical' ? 'IDENTICAL' : `${result.differences} differences`);
        for (const line of result.lines) console.log(line.slice(0, 300));
    }
    return result.status === 'identical' ? 0 : 1;
}

if (require.main === module) {
    const args = process.argv.slice(2);
    if (args[0] === '--json') {
        try {
            process.exitCode = run(args, true);
        } catch (error) {
            console.error(JSON.stringify({ status: 'error', error: String(error && error.message ? error.message : error) }));
            process.exitCode = 2;
        }
    } else {
        process.exitCode = run(args, false);
    }
}

module.exports = { load, inspect, compare };
