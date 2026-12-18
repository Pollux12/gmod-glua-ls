'use strict';

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { test } = require('node:test');

const ROOT = path.resolve(__dirname, '..');
const DIFF = path.join(ROOT, 'tools', 'diagnostics_diff.js');

function diagnostic(message = 'problem', severity = 1, line = 0) {
    return {
        file: '/workspace/lua/a.lua',
        diagnostics: [{
            code: 'test-diagnostic',
            message,
            range: {
                start: { line, character: 0 },
                end: { line, character: 1 },
            },
            severity,
        }],
    };
}

function writeJson(file, value) {
    fs.mkdirSync(path.dirname(file), { recursive: true });
    fs.writeFileSync(file, `${JSON.stringify(value, null, 2)}\n`);
}

function executable(file, content) {
    fs.writeFileSync(file, content);
    fs.chmodSync(file, 0o755);
}

function fixture(t) {
    const repo = fs.mkdtempSync(path.join(os.tmpdir(), 'gluals-validate-'));
    t.after(() => fs.rmSync(repo, { recursive: true, force: true }));
    const tools = path.join(repo, 'tools');
    const bin = path.join(repo, 'bin');
    const out = path.join(repo, 'out');
    const ref = path.join(repo, 'ref');
    fs.mkdirSync(tools, { recursive: true });
    fs.mkdirSync(bin, { recursive: true });
    fs.mkdirSync(ref, { recursive: true });
    for (const name of ['validate.sh', 'diagnostics_diff.js']) {
        fs.copyFileSync(path.join(ROOT, 'tools', name), path.join(tools, name));
    }
    fs.writeFileSync(path.join(tools, 'lsp_drift.test.js'), "const { test } = require('node:test'); test('stub', () => {});\n");
    fs.writeFileSync(path.join(tools, 'lsp_drift.js'), `
console.log(process.env.STUB_GATE_OUTPUT || '');
process.exit(Number(process.env.STUB_GATE_RC || 0));
`);
    const current = path.join(repo, 'current.json');
    writeJson(current, [{ file: '/workspace/lua/a.lua', diagnostics: [] }]);
    executable(path.join(bin, 'glua_check'), `#!/usr/bin/env bash
set -u
output=
while [ "$#" -gt 0 ]; do
  if [ "$1" = --output ]; then output=$2; shift 2; else shift; fi
done
case "\${STUB_CHECK_MODE:-ok}" in
  ok) cp "$STUB_CHECK_JSON" "$output" ;;
  malformed) printf '{not json\\n' > "$output" ;;
  partial) printf '[{"file":"/workspace/a.lua","diagnostics":[' > "$output" ;;
  missing) rm -f "$output" ;;
esac
if [ -n "\${STUB_CHECK_LOG:-}" ]; then printf '%s\\n' "$STUB_CHECK_LOG" >&2; fi
if [ -n "\${GLUALS_CHECK_CACHE:-}" ] && [ -n "\${STUB_CACHE_LOG:-}" ]; then printf '%s\\n' "$STUB_CACHE_LOG" >&2; fi
if [ -n "\${GLUALS_CHECK_QUERY:-}" ] && [ -n "\${STUB_QUERY_LOG:-}" ]; then printf '%s\\n' "$STUB_QUERY_LOG" >&2; fi
exit "\${STUB_CHECK_RC:-0}"
`);
    executable(path.join(bin, 'determinism'), `#!/usr/bin/env bash
printf '%s\\n' "\${STUB_DET_OUTPUT:-}"
exit "\${STUB_DET_RC:-0}"
`);
    executable(path.join(bin, 'glua_ls'), '#!/usr/bin/env bash\nexit 0\n');
    executable(path.join(bin, 'cargo'), `#!/usr/bin/env bash
case " $* " in
  *" build "*) rc="\${STUB_BUILD_RC:-0}" ;;
  *" -p glua_ls "*) rc="\${STUB_LS_SUITE_RC:-0}" ;;
  *) if [ "\${GLUALS_CHECK_FINGERPRINTS:-}" = 1 ]; then rc="\${STUB_FINGERPRINT_RC:-0}"; else rc="\${STUB_CARGO_RC:-0}"; fi ;;
esac
printf '%s\\n' "\${STUB_CARGO_OUTPUT:-test result: ok}"
exit "$rc"
`);
    const dirs = {};
    for (const name of ['annotations', 'vb', 'cityrp', 'gamemodes']) {
        dirs[name] = path.join(repo, name);
        fs.mkdirSync(dirs[name], { recursive: true });
    }
    fs.mkdirSync(path.join(dirs.gamemodes, 'demo'));
    return { repo, bin, out, ref, current, dirs };
}

function run(f, tier = 'change', overrides = {}) {
    const env = {
        ...process.env,
        PATH: `${f.bin}:${process.env.PATH}`,
        GLUALS_ANNOTATIONS: f.dirs.annotations,
        GLUALS_VB: f.dirs.vb,
        GLUALS_CITYRP: f.dirs.cityrp,
        GLUALS_GAMEMODES: f.dirs.gamemodes,
        VALIDATE_BIN: f.bin,
        VALIDATE_OUT: f.out,
        SKIP_BUILD: '1',
        STUB_CHECK_JSON: f.current,
    };
    delete env.VALIDATE_REF;
    delete env.CHECK_CACHE;
    delete env.CHECK_QUERY;
    for (const [key, value] of Object.entries(overrides)) {
        if (value === undefined) delete env[key];
        else env[key] = String(value);
    }
    const result = spawnSync('bash', ['tools/validate.sh', tier], {
        cwd: f.repo,
        env,
        encoding: 'utf8',
        timeout: 20000,
        maxBuffer: 10 * 1024 * 1024,
    });
    const summaryFile = path.join(f.out, 'summary.json');
    result.summary = fs.existsSync(summaryFile) ? JSON.parse(fs.readFileSync(summaryFile, 'utf8')) : null;
    return result;
}

function step(summary, name) {
    const found = summary.steps.find((candidate) => candidate.name === name);
    assert.ok(found, `missing step ${name}`);
    return found;
}

function agreement(result, status, label) {
    assert.equal(result.error, undefined);
    assert.equal(result.status, status, result.stdout + result.stderr);
    assert.ok(result.summary, result.stdout + result.stderr);
    assert.equal(result.summary.exit_code, status);
    assert.equal(result.summary.result, label);
}

test('standalone diff keeps its CLI contract and rejects malformed JSON in structured mode', (t) => {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'gluals-diff-'));
    t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
    const reference = path.join(dir, 'reference.json');
    const current = path.join(dir, 'current.json');
    writeJson(reference, [{ file: '/workspace/lua/a.lua', diagnostics: [] }]);
    writeJson(current, [diagnostic()]);
    let result = spawnSync(process.execPath, [DIFF, reference, reference], { encoding: 'utf8' });
    assert.equal(result.status, 0);
    assert.equal(result.stdout, 'IDENTICAL\n');
    result = spawnSync(process.execPath, [DIFF, reference, current], { encoding: 'utf8' });
    assert.equal(result.status, 1);
    assert.match(result.stdout, /^1 differences\n\+ /);
    fs.writeFileSync(current, '{bad\n');
    result = spawnSync(process.execPath, [DIFF, '--json', reference, current], { encoding: 'utf8' });
    assert.equal(result.status, 2);
    assert.equal(JSON.parse(result.stderr).status, 'error');
    const mixed = path.join(dir, 'mixed.json');
    writeJson(mixed, [
        { file: '/workspace/a.lua', diagnostics: [] },
        { file: 'relative.lua', diagnostics: [] },
    ]);
    result = spawnSync(process.execPath, [DIFF, '--json', mixed, mixed], { encoding: 'utf8', timeout: 2000 });
    assert.equal(result.status, 0, String(result.error));
});

test('clean change tier passes and explicitly records an unconfigured comparison', (t) => {
    const f = fixture(t);
    const result = run(f);
    agreement(result, 0, 'PASS');
    const corpus = step(result.summary, 'vb_corpus');
    assert.equal(corpus.outcome, 'PASS');
    assert.equal(corpus.comparison.status, 'not_compared');
    assert.equal(corpus.comparison.reason, 'no reference configured');
    assert.equal(corpus.diagnostics.added, 0);
    assert.equal(corpus.diagnostics.removed, 0);
    assert.equal(corpus.log, path.join(f.out, 'vb_corpus.log'));
    assert.equal(corpus.check_log, path.join(f.out, 'vb.check.log'));
    assert.equal(fs.existsSync(corpus.log), true);
    assert.equal(fs.existsSync(corpus.check_log), true);
    const build = step(result.summary, 'build');
    assert.equal(build.outcome, 'SKIPPED');
    assert.equal(build.raw_status, null);
    assert.equal(build.log, null);
    assert.match(build.detail, /VALIDATE_BIN and SKIP_BUILD/);
});

test('SKIP_BUILD alone is recorded when prebuilt binaries are not configured', (t) => {
    const f = fixture(t);
    const release = path.join(f.repo, 'target', 'release');
    fs.mkdirSync(release, { recursive: true });
    for (const name of ['glua_check', 'glua_ls', 'determinism']) {
        fs.copyFileSync(path.join(f.bin, name), path.join(release, name));
        fs.chmodSync(path.join(release, name), 0o755);
    }
    const result = run(f, 'change', { VALIDATE_BIN: '', SKIP_BUILD: '1' });
    agreement(result, 0, 'PASS');
    const build = step(result.summary, 'build');
    assert.equal(build.outcome, 'SKIPPED');
    assert.equal(build.raw_status, null);
    assert.equal(build.detail, 'SKIP_BUILD is set');
});

test('step tier keeps the CityRP checks and passes when they are clean', (t) => {
    const f = fixture(t);
    const result = run(f, 'step');
    agreement(result, 0, 'PASS');
    assert.equal(step(result.summary, 'cityrp_corpus').outcome, 'PASS');
    assert.equal(step(result.summary, 'cityrp_det').outcome, 'PASS');
    assert.equal(step(result.summary, 'cityrp_gate').outcome, 'PASS');
    assert.equal(result.summary.steps.some((candidate) => candidate.name === 'vb_corpus'), false);
});

test('complete error diagnostics may exit 1 without becoming a runner failure', (t) => {
    const f = fixture(t);
    writeJson(f.current, [diagnostic()]);
    const result = run(f, 'change', { STUB_CHECK_RC: 1 });
    agreement(result, 0, 'PASS');
    assert.equal(step(result.summary, 'vb_corpus').check_status, 1);
});

test('valid parent differences produce review with diagnostic counts', (t) => {
    const f = fixture(t);
    writeJson(f.current, [diagnostic('new')]);
    writeJson(path.join(f.ref, 'vb.json'), [{ file: '/workspace/lua/a.lua', diagnostics: [] }]);
    let result = run(f, 'change', { VALIDATE_REF: f.ref, STUB_CHECK_RC: 1 });
    agreement(result, 2, 'REVIEW REQUIRED');
    let corpus = step(result.summary, 'vb_corpus');
    assert.equal(corpus.outcome, 'REVIEW REQUIRED');
    assert.equal(corpus.raw_status, 2);
    assert.equal(corpus.check_status, 1);
    assert.equal(corpus.diff_status, 1);
    assert.deepEqual(corpus.diagnostics, { added: 1, removed: 0 });
    assert.equal(corpus.comparison.status, 'compared');
    writeJson(f.current, [{ file: '/workspace/lua/a.lua', diagnostics: [] }]);
    writeJson(path.join(f.ref, 'vb.json'), [diagnostic('old')]);
    result = run(f, 'change', { VALIDATE_REF: f.ref });
    agreement(result, 2, 'REVIEW REQUIRED');
    corpus = step(result.summary, 'vb_corpus');
    assert.deepEqual(corpus.diagnostics, { added: 0, removed: 1 });
});

test('benign panic and timeout text in diagnostics and paths remains reviewable', (t) => {
    const f = fixture(t);
    const current = diagnostic('benign panicked timeout text');
    current.file = '/workspace/timeout/panicked.lua';
    writeJson(f.current, [current]);
    writeJson(path.join(f.ref, 'vb.json'), [{ file: current.file, diagnostics: [] }]);
    const result = run(f, 'change', {
        VALIDATE_REF: f.ref,
        STUB_CHECK_RC: 1,
        STUB_CHECK_LOG: 'warning: /tmp/timeout/panicked.lua',
    });
    agreement(result, 2, 'REVIEW REQUIRED');
    assert.equal(step(result.summary, 'vb_corpus').outcome, 'REVIEW REQUIRED');
});

test('anchored Rust panic evidence fails with otherwise valid diagnostics', (t) => {
    const f = fixture(t);
    writeJson(f.current, [diagnostic()]);
    const result = run(f, 'change', {
        STUB_CHECK_RC: 1,
        STUB_CHECK_LOG: "thread 'worker' panicked at crates/glua_check/src/lib.rs:10:5: boom",
    });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'vb_corpus').check_status, 1);
});

test('a real failure wins over a valid diagnostic review', (t) => {
    const f = fixture(t);
    writeJson(f.current, [diagnostic('new')]);
    writeJson(path.join(f.ref, 'vb.json'), [{ file: '/workspace/lua/a.lua', diagnostics: [] }]);
    const result = run(f, 'change', { VALIDATE_REF: f.ref, STUB_CHECK_RC: 1, STUB_DET_RC: 4 });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'vb_corpus').outcome, 'REVIEW REQUIRED');
    assert.equal(step(result.summary, 'vb_det').outcome, 'FAIL');
    assert.equal(step(result.summary, 'vb_det').raw_status, 4);
});

test('missing and malformed references and current output fail rather than review', (t) => {
    const f = fixture(t);
    let result = run(f, 'change', { VALIDATE_REF: f.ref });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'vb_corpus').comparison.reason, 'reference file missing');
    writeJson(path.join(f.ref, 'vb.json'), [{ file: '/workspace/lua/a.lua', diagnostics: [] }]);
    fs.writeFileSync(path.join(f.ref, 'vb.json'), '{bad\n');
    result = run(f, 'change', { VALIDATE_REF: f.ref });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'vb_corpus').diff_status, 2);
    assert.equal(step(result.summary, 'vb_corpus').outcome, 'FAIL');
    result = run(f, 'change', { STUB_CHECK_MODE: 'malformed', STUB_CHECK_RC: 1 });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'vb_corpus').outcome, 'FAIL');
});

test('interrupted, operational, and stale checker runs cannot pass', (t) => {
    const f = fixture(t);
    let result = run(f, 'change', { STUB_CHECK_RC: 124 });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'vb_corpus').check_status, 124);
    result = run(f, 'change', { STUB_CHECK_RC: 1, STUB_CHECK_LOG: 'Error: "failed to load workspace"' });
    agreement(result, 1, 'FAIL');
    result = run(f, 'change', { STUB_CHECK_RC: 1 });
    agreement(result, 1, 'FAIL');
    fs.mkdirSync(f.out, { recursive: true });
    writeJson(path.join(f.out, 'vb.json'), [diagnostic('stale')]);
    result = run(f, 'change', { STUB_CHECK_MODE: 'missing', STUB_CHECK_RC: 1 });
    agreement(result, 1, 'FAIL');
    assert.equal(fs.existsSync(path.join(f.out, 'vb.json')), false);
});

test('cache and query mismatches and interrupted optional checks fail', (t) => {
    const f = fixture(t);
    let result = run(f, 'change', {
        CHECK_CACHE: 1,
        CHECK_QUERY: 1,
        STUB_CACHE_LOG: '[cache] mismatch stored fresh',
        STUB_QUERY_LOG: '[query] kind mismatch',
    });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'vb_cache').outcome, 'FAIL');
    assert.equal(step(result.summary, 'vb_query').outcome, 'FAIL');
    result = run(f, 'change', { CHECK_CACHE: 1, STUB_CHECK_RC: 124 });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'vb_cache').check_status, 124);
    result = run(f, 'change', {
        CHECK_CACHE: 1,
        CHECK_QUERY: 1,
        STUB_CACHE_LOG: '[cache] stats mismatches: 0',
        STUB_QUERY_LOG: '[query] stats mismatches: 0',
    });
    agreement(result, 0, 'PASS');
});

test('tool-specific failure markers reject genuine failures but not arbitrary text', (t) => {
    const f = fixture(t);
    let result = run(f, 'change', { STUB_DET_OUTPUT: 'LOCALITY vb: 1 file(s) beyond the edited set' });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'vb_det').raw_status, 0);
    assert.equal(step(result.summary, 'vb_det').outcome, 'FAIL');
    result = run(f, 'change', { STUB_GATE_OUTPUT: 'FAILED: 1 difference(s) from the cold check' });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'vb_gate').outcome, 'FAIL');
    result = run(f, 'change', { STUB_GATE_OUTPUT: 'FAILED' });
    agreement(result, 0, 'PASS');
    assert.equal(step(result.summary, 'vb_gate').outcome, 'PASS');
});

test('phase records background raw failures and combined wall timing', (t) => {
    const f = fixture(t);
    let result = run(f, 'phase');
    agreement(result, 0, 'PASS');
    assert.equal(step(result.summary, 'suite_fingerprints').raw_status, 0);
    assert.equal(step(result.summary, 'suite_ls').raw_status, 0);
    result = run(f, 'phase', { STUB_LS_SUITE_RC: 7 });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'suite_ls').raw_status, 7);
    assert.equal(step(result.summary, 'suite_ls').outcome, 'FAIL');
    assert.equal(step(result.summary, 'suites').outcome, 'FAIL');
    assert.match(step(result.summary, 'suites').detail, /combined background wall/);
    assert.match(result.summary.timing, /wall clock/);
    assert.match(result.stdout, /combined wall \(overlaps other steps/);
    result = run(f, 'phase', { STUB_CARGO_OUTPUT: 'test result: FAILED' });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'suite_ls').raw_status, 0);
    assert.equal(step(result.summary, 'suite_ls').outcome, 'FAIL');
    assert.equal(step(result.summary, 'suites').outcome, 'FAIL');
});

test('missing required env fails before background suites start', (t) => {
    const f = fixture(t);
    const result = run(f, 'phase', { GLUALS_CITYRP: undefined });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'runner').outcome, 'FAIL');
    assert.equal(result.summary.steps.length, 1);
    assert.equal(fs.existsSync(path.join(f.out, 'suite_fingerprints.log')), false);
});

test('build failure preserves its log and writes a failing summary', (t) => {
    const f = fixture(t);
    let result = run(f, 'change', { VALIDATE_BIN: undefined, SKIP_BUILD: undefined, STUB_BUILD_RC: 9 });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'build').raw_status, 9);
    assert.equal(fs.existsSync(path.join(f.out, 'build.log')), true);
    assert.equal(result.summary.steps.length, 1);
    result = run(f, 'change', {
        VALIDATE_BIN: undefined,
        SKIP_BUILD: undefined,
        STUB_CARGO_OUTPUT: "thread 'main' panicked at build.rs:1:1: boom",
    });
    agreement(result, 1, 'FAIL');
    assert.equal(step(result.summary, 'build').raw_status, 0);
    assert.equal(step(result.summary, 'build').outcome, 'FAIL');
});
