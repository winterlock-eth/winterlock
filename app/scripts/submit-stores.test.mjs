import test from 'node:test'
import assert from 'node:assert/strict'
import { createHash, createHmac } from 'node:crypto'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { firefoxManifest } from './manifests.mjs'
import { candidate, run } from './submit-stores.mjs'

const env = {
  CWS_PUBLISHER_ID: 'publisher', CWS_EXTENSION_ID: 'a'.repeat(32), CWS_ACCESS_TOKEN: 'test',
  AMO_CHANNEL: 'listed', AMO_JWT_ISSUER: 'test-issuer', AMO_JWT_SECRET: 'test-secret',
}
const files = {
  version: '0.4.0', chrome: Buffer.from('Chrome'), firefox: Buffer.from('Firefox'),
  source: Buffer.from('source'), notes: 'notes', reviewer: 'reviewer instructions',
}
const item = { name: 'publishers/publisher/items/' + env.CWS_EXTENSION_ID, itemId: env.CWS_EXTENSION_ID }
const published = { distributionChannels: [{ crxVersion: '0.2.0' }] }
const publicPage = {
  id: 3161425, guid: 'winterlock@citizentech.de', slug: 'winterlock', status: 'public', is_disabled: false,
  current_version: { id: 6838244, version: '0.2.2', file: { status: 'public' } },
}
const firefox = { ...publicPage, channels: ['listed'], latest_listed_version: publicPage.current_version }
const uuid = 'ac10a9bd-8b84-4d80-81c0-f95ecdecd558'
const validated = { uuid, channel: 'listed', valid: true, submitted: false, processed: true, version: files.version }
const revision = { id: 654, version: files.version, channel: 'listed' }

function stores(t, overrides = {}) {
  const calls = []
  const nonces = new Set()
  t.mock.method(globalThis, 'fetch', async (url, opts) => {
    const { method, headers, body } = opts
    const { hostname, pathname } = new URL(url)
    assert.equal(opts.redirect, 'error')
    let key
    if (hostname === 'chromewebstore.googleapis.com') {
      assert.equal(headers.Authorization, 'Bearer test')
      key = pathname.split(':')[1]
      assert.equal(pathname, (key === 'upload' ? '/upload' : '') + '/v2/' + item.name + ':' + key)
    } else if (url === 'https://addons.mozilla.org/api/v5/addons/addon/winterlock/') {
      assert.equal(headers.Authorization, undefined)
      key = 'publicPage'
    } else {
      assert.equal(hostname, 'addons.mozilla.org')
      const [alg, payload, signature] = headers.Authorization.slice(4).split('.')
      assert.equal(signature, createHmac('sha256', env.AMO_JWT_SECRET).update(alg + '.' + payload).digest('base64url'))
      const token = JSON.parse(Buffer.from(payload, 'base64url'))
      assert.equal(token.iss, env.AMO_JWT_ISSUER)
      assert.ok(token.exp > token.iat && token.exp - token.iat <= 300)
      assert.ok(!nonces.has(token.jti))
      nonces.add(token.jti)
      key = pathname.replace('/api/v5/addons/', '').replace('addon/' + firefox.guid + '/', '') || 'addon'
      if (key === 'upload/' + uuid + '/') {
        assert.match(url, /\?full_check=true&addon=3161425$/)
        key = 'validate'
      }
    }
    calls.push({ key, method, body })
    const response = {
      fetchStatus: { ...item, publishedItemRevisionStatus: published },
      upload: { ...item, uploadState: 'SUCCEEDED', crxVersion: files.version },
      publish: { ...item, state: 'PENDING_REVIEW' },
      publicPage, addon: firefox, 'upload/': { uuid }, validate: validated,
      'versions/': revision, 'versions/654/': revision,
      ...overrides,
    }[key]
    assert.ok(response, 'Unexpected API request ' + key)
    if (response instanceof Response) return response
    return Response.json(Array.isArray(response) ? response.shift() : response)
  })
  return calls
}
const writes = calls => calls.filter(c => c.method !== 'GET').map(c => c.key)

test('check matches the public and authenticated listing without writing', async t => {
  const calls = stores(t)
  await run('check-both', env)
  assert.deepEqual(calls.map(c => c.key), ['fetchStatus', 'publicPage', 'addon'])
  assert.deepEqual(writes(calls), [])
})

test('both stores get tested bytes, staged Chrome review and public Firefox with matching source', async t => {
  const calls = stores(t, { validate: [{ processed: false }, validated] })
  await run('submit-chrome-and-public-firefox', env, files, async () => {})
  assert.deepEqual(writes(calls), ['upload', 'publish', 'upload/', 'versions/', 'versions/654/'])
  const body = key => calls.find(c => c.key === key).body
  assert.deepEqual(body('upload'), files.chrome)
  assert.deepEqual(JSON.parse(body('publish')), { publishType: 'STAGED_PUBLISH', skipReview: false })
  assert.equal(body('upload/').get('channel'), 'listed')
  assert.equal(await body('upload/').get('upload').text(), 'Firefox')
  assert.equal(await body('versions/').get('source').text(), 'source')
  assert.equal(body('versions/').get('approval_notes'), files.reviewer)
  assert.equal(body('versions/').get('upload'), uuid)
  assert.equal(JSON.parse(body('versions/654/')).release_notes['en-US'], files.notes)
})

test('asynchronous Chrome upload waits for success', async t => {
  const calls = stores(t, {
    upload: { ...item, uploadState: 'IN_PROGRESS' },
    fetchStatus: [item, { ...item, lastAsyncUploadState: 'IN_PROGRESS' }, { ...item, lastAsyncUploadState: 'SUCCEEDED' }],
  })
  await run('submit-chrome', env, files, async () => {})
  assert.deepEqual(calls.map(c => c.key), ['fetchStatus', 'upload', 'fetchStatus', 'fetchStatus', 'publish'])
})

for (const [label, overrides] of Object.entries({
  'Chrome staged': { fetchStatus: { ...item, submittedItemRevisionStatus: { state: 'STAGED' } } },
  'Chrome version exists': { fetchStatus: { ...item, publishedItemRevisionStatus: { distributionChannels: [{ crxVersion: '0.4' }] } } },
  'Chrome identity mismatch': { fetchStatus: { ...item, itemId: 'b'.repeat(32) } },
  'Firefox disabled': { addon: { ...firefox, is_disabled: true } },
  'Firefox only unlisted': { addon: { ...firefox, channels: ['unlisted'] } },
  'Firefox page hidden': { publicPage: { ...publicPage, status: 'disabled' } },
  'Firefox page points to another item': { publicPage: { ...publicPage, id: 98765 } },
  'Firefox pending update': { addon: { ...firefox, latest_listed_version: { id: 654, version: '0.3.0' } } },
  'Firefox identity mismatch': { addon: { ...firefox, guid: 'different' } },
  'Firefox newer version': { addon: { ...firefox, latest_unlisted_version: { version: '0.10' } } },
})) {
  test(label + ' blocks both writes', async t => {
    const calls = stores(t, overrides)
    await assert.rejects(run('submit-chrome-and-public-firefox', env, files))
    assert.deepEqual(writes(calls), [])
  })
}

test('do not publish if a staged revision appeared after upload', async t => {
  const calls = stores(t, { fetchStatus: [item, { ...item, submittedItemRevisionStatus: { state: 'STAGED' } }] })
  await assert.rejects(run('submit-chrome', env, files), /submission/)
  assert.deepEqual(writes(calls), ['upload'])
})

test('invalid Firefox validation never creates a version', async t => {
  const calls = stores(t, { validate: { ...validated, valid: false } })
  await assert.rejects(run('submit-public-firefox', env, files), /validation/)
  assert.deepEqual(writes(calls), ['upload/'])
})

test('a visibility change during AMO validation blocks version creation', async t => {
  const calls = stores(t, { publicPage: [publicPage, { ...publicPage, is_disabled: true }] })
  await assert.rejects(run('submit-public-firefox', env, files), /public Firefox listing/)
  assert.deepEqual(writes(calls), ['upload/'])
})

test('old operation names cannot authorize a public release', async t => {
  const calls = stores(t)
  for (const op of ['submit-both', 'submit-firefox']) await assert.rejects(run(op, env, files), /Unknown store/)
  assert.deepEqual(calls, [])
})

test('unlisted upload cannot become a public version', async t => {
  const calls = stores(t, { validate: { ...validated, channel: 'unlisted' } })
  await assert.rejects(run('submit-public-firefox', env, files), /validation/)
  assert.deepEqual(writes(calls), ['upload/'])
})

test('unset channel blocks Firefox submission', async t => {
  const calls = stores(t)
  await assert.rejects(run('submit-public-firefox', { ...env, AMO_CHANNEL: '' }, files), /AMO_CHANNEL=listed/)
  assert.deepEqual(writes(calls), [])
})

test('a failed publish is never retried and does not expose a store error body', async t => {
  const calls = stores(t, { publish: new Response('sensitive', { status: 503 }) })
  await assert.rejects(run('submit-chrome-and-public-firefox', env, files), e => e.message.includes('503') && !e.message.includes('sensitive'))
  assert.deepEqual(writes(calls), ['upload', 'publish'])
})

test('require tested digests, commit and version before using bytes', t => {
  const dir = mkdtempSync(join(tmpdir(), 'store-test-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const hash = data => createHash('sha256').update(data).digest('hex')
  const commit = 'a'.repeat(40)
  const contents = {
    'build.json': JSON.stringify({ commit, version: files.version, networks: [1] }),
    'FIREFOX.md': '**Reviewer notes**\n  > rebuild',
    'RELEASE-NOTES.md': files.notes,
    'winterlock-extension-0.4.0-store.zip': files.chrome,
    'winterlock-extension-0.4.0-firefox.zip': files.firefox,
    'winterlock-extension-0.4.0-source.zip': files.source,
  }
  const sums = Object.entries(contents).map(([name, data]) => {
    writeFileSync(join(dir, name), data)
    return hash(data) + '  ' + name + '\n'
  }).join('')
  writeFileSync(join(dir, 'SHA256SUMS'), sums)
  const params = { GITHUB_SHA: commit, VERSION: files.version, SUMS_SHA256: hash(sums) }
  assert.deepEqual(candidate(dir, params).source, files.source)
  assert.throws(() => candidate(dir, { ...params, GITHUB_SHA: 'b'.repeat(40) }), /commit/)
  assert.throws(() => candidate(dir, { ...params, VERSION: '0.4.1' }), /version/)
  assert.throws(() => candidate(dir, { ...params, SUMS_SHA256: 'untrusted' }), /checksum/)
  writeFileSync(join(dir, 'winterlock-extension-0.4.0-store.zip'), 'tampered')
  assert.throws(() => candidate(dir, params), /checksum/)

  // Even an internally consistent, trusted preparation must not submit
  // a disabled package or the development exercise.
  for (const networks of [undefined, [], [31337], [31338], [1, 31337], [1, 31338], ['1']]) {
    const build = JSON.stringify({ commit, version: files.version, networks })
    const closedSums = hash(build) + '  build.json\n'
    writeFileSync(join(dir, 'build.json'), build)
    writeFileSync(join(dir, 'SHA256SUMS'), closedSums)
    assert.throws(() => candidate(dir, { ...params, SUMS_SHA256: hash(closedSums) }), /disabled or local/)
  }
})

test('the no-collection declaration is limited to the disabled Firefox package', () => {
  const input = {
    description: 'Wallet access is unavailable.', background: { service_worker: 'background.js' },
    side_panel: { default_path: 'index.html' }, icons: {},
  }
  const gecko = firefoxManifest(input).browser_specific_settings.gecko
  assert.deepEqual(gecko.data_collection_permissions, { required: ['none'] })
  assert.throws(() => firefoxManifest({ ...input, content_scripts: [{}] }), /provider/)
})
