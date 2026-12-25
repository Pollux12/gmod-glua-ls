'use strict';

const assert = require('node:assert/strict');
const { test } = require('node:test');
const path = require('node:path');
const { anchorOutsidePaths, settlePush } = require('./lsp_drift');

test('push diagnostics wait for a deletion to finish even when publishes are quiet', async () => {
    let shown = [];
    let finishDeletion;
    const reindexed = new Promise((resolve) => {
        finishDeletion = () => {
            shown = ['undefined-field', 'unchecked-nil-access'];
            resolve({ message: { result: [] } });
        };
    });
    const client = {
        statusAt: new Map([['startupComplete', 0]]),
        request: (method) => {
            assert.equal(method, 'workspace/symbol');
            return reindexed;
        },
        waitForPublishQuiet: async () => {},
    };
    const settled = settlePush(client, 1);
    setImmediate(finishDeletion);
    await settled;
    assert.deepEqual(shown, ['undefined-field', 'unchecked-nil-access']);
});

test('a copied workspace reads the libraries its config names outside it', () => {
    const root = path.resolve('garrysmod', 'gamemodes', 'cityrp');
    const outside = path.resolve('garrysmod', 'addons', 'wire').replace(/\\/g, '/');
    const config = '{ "library": [{ "path": "../../addons/wire" }, "./own", "**/*.lua"] }';
    assert.equal(
        anchorOutsidePaths(config, root),
        `{ "library": [{ "path": ${JSON.stringify(outside)} }, "./own", "**/*.lua"] }`,
    );
});
