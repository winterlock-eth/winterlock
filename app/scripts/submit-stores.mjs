// Run only after environment approval, on a fresh runner. No dependencies or build steps.
// Do not log request/response bodies, headers, exceptions from fetch or signed URLs.
import { createHash, createHmac, randomUUID } from 'node:crypto'
import { readFileSync, appendFileSync } from 'node:fs'
import { join } from 'node:path'
import { setTimeout as sleep } from 'node:timers/promises'

const chromeApi = 'https://chromewebstore.googleapis.com'
const amoApi = 'https://addons.mozilla.org/api/v5/addons'
const guid = 'winterlock@citizentech.de'
const addon = amoApi + '/addon/' + guid + '/'
const sha = data => createHash('sha256').update(data).digest('hex')

class Stop extends Error {}
function requireThat(ok, message) {
  if (!ok) throw new Stop(message)
}

function report(message) {
  // Mock submissions in unit tests must never appear in a real Actions summary.
  if (!import.meta.main) return
  console.log(message)
  if (process.env.GITHUB_STEP_SUMMARY) appendFileSync(process.env.GITHUB_STEP_SUMMARY, message + '\n\n')
}

// The expected checksum file digest comes from the successful test job, outside the artifact.
export function candidate(dir, { VERSION, GITHUB_SHA, SUMS_SHA256 }) {
  const sums = readFileSync(join(dir, 'SHA256SUMS'))
  requireThat(sha(sums) === SUMS_SHA256, 'The checksum file differs from the tested one.')
  requireThat(/^\d+\.\d+\.\d+$/.test(VERSION) && /^[a-f0-9]{40}$/.test(GITHUB_SHA), 'Missing release identity.')
  function read(name) {
    const bytes = readFileSync(join(dir, name))
    requireThat(sums.toString().split('\n').includes(sha(bytes) + '  ' + name), 'Candidate checksum mismatch.')
    return bytes
  }
  const build = JSON.parse(read('build.json'))
  requireThat(build.commit === GITHUB_SHA && build.version === VERSION, 'Wrong commit or version.')
  const base = 'winterlock-extension-' + VERSION
  const reviewer = read('FIREFOX.md').toString().split('**Reviewer notes**')[1]?.replace(/^  > ?/gm, '').trim()
  requireThat(reviewer, 'Missing Firefox reviewer instructions.')
  return {
    version: VERSION, chrome: read(base + '-store.zip'), firefox: read(base + '-firefox.zip'),
    source: read(base + '-source.zip'), notes: read('RELEASE-NOTES.md').toString().trim(),
    reviewer: 'Commit ' + GITHUB_SHA + '\n\n' + reviewer,
  }
}

function jwt(issuer, key) {
  const now = Math.floor(Date.now() / 1000)
  const encode = x => Buffer.from(JSON.stringify(x)).toString('base64url')
  const body = encode({ alg: 'HS256', typ: 'JWT' }) + '.' +
    encode({ iss: issuer, iat: now, exp: now + 120, jti: randomUUID() })
  return body + '.' + createHmac('sha256', key).update(body).digest('base64url')
}

// Never follow redirects with credentials or retry mutations after an ambiguous response.
async function request(label, url, authorization, { method = 'GET', body, type } = {}) {
  const headers = { Authorization: authorization }
  if (type) headers['Content-Type'] = type
  const response = await fetch(url, { method, headers, body, redirect: 'error', signal: AbortSignal.timeout(90000) })
  requireThat(response.ok, label + ' failed (HTTP ' + response.status + '). Inspect the store before retrying.')
  return response.json()
}

function higher(version, previous) {
  if (!previous) return
  requireThat(/^\d+(\.\d+){0,3}$/.test(previous), 'Unknown store version format.')
  const parts = version.split('.').map(Number)
  const old = previous.split('.').map(Number)
  for (let i = 0; i < 4; i++) {
    const diff = (parts[i] ?? 0) - (old[i] ?? 0)
    if (diff > 0) return
    if (diff < 0) break
  }
  throw new Stop('Version already submitted or older than the store version. Check both dashboards.')
}

function chromeStore({ CWS_ACCESS_TOKEN, CWS_PUBLISHER_ID, CWS_EXTENSION_ID }, wait) {
  requireThat(CWS_ACCESS_TOKEN && /^[A-Za-z0-9_-]+$/.test(CWS_PUBLISHER_ID || '') &&
    /^[a-p]{32}$/.test(CWS_EXTENSION_ID), 'Missing Chrome token or invalid Chrome destination.')
  const name = 'publishers/' + CWS_PUBLISHER_ID + '/items/' + CWS_EXTENSION_ID
  async function call(action, options) {
    const prefix = action === 'upload' ? '/upload/v2/' : '/v2/'
    const data = await request('Chrome ' + action, chromeApi + prefix + name + ':' + action,
      'Bearer ' + CWS_ACCESS_TOKEN, options)
    requireThat(data.name === name && data.itemId === CWS_EXTENSION_ID, 'Unexpected Chrome destination.')
    return data
  }
  function ready(status, version) {
    // A publish call against a staged revision can RELEASE it. Never call it in that state.
    requireThat(!status.takenDown && !status.warned && !status.submittedItemRevisionStatus,
      'Chrome has a submission or policy issue. Inspect the dashboard before continuing.')
    for (const channel of status.publishedItemRevisionStatus?.distributionChannels ?? []) {
      higher(version, channel.crxVersion)
    }
  }
  return {
    async check(version) {
      const status = await call('fetchStatus')
      report('Chrome item matched. Existing submission ' + (status.submittedItemRevisionStatus ? 'present.' : 'absent.'))
      if (!version) return
      ready(status, version)
      requireThat(status.lastAsyncUploadState !== 'IN_PROGRESS', 'Chrome upload already in progress.')
    },
    async submit(files) {
      const upload = await call('upload', { method: 'POST', type: 'application/zip', body: files.chrome })
      const asyncUpload = upload.uploadState === 'IN_PROGRESS'
      requireThat(asyncUpload || (upload.uploadState === 'SUCCEEDED' && upload.crxVersion === files.version),
        'Chrome upload failed or returned a different version.')
      let status = await call('fetchStatus')
      for (let i = 0; asyncUpload && status.lastAsyncUploadState === 'IN_PROGRESS' && i < 60; i++) {
        await wait(5000)
        status = await call('fetchStatus')
      }
      requireThat(!asyncUpload || status.lastAsyncUploadState === 'SUCCEEDED', 'Chrome upload not confirmed.')
      ready(status, files.version)
      const result = await call('publish', { method: 'POST', type: 'application/json',
        body: JSON.stringify({ publishType: 'STAGED_PUBLISH', skipReview: false }) })
      requireThat(['PENDING_REVIEW', 'STAGED'].includes(result.state), 'Unexpected Chrome state. Inspect the dashboard.')
      report('Chrome ' + files.version + ' submitted for staged review. State ' + result.state + '.')
    },
  }
}

function firefoxStore({ AMO_JWT_ISSUER, AMO_JWT_SECRET, AMO_CHANNEL }, wait) {
  requireThat(AMO_JWT_ISSUER && AMO_JWT_SECRET, 'Missing Mozilla API credentials.')
  const call = (label, url, options) =>
    request('Firefox ' + label, url, 'JWT ' + jwt(AMO_JWT_ISSUER, AMO_JWT_SECRET), options)
  async function check(version) {
    const info = await call('add-on lookup', addon)
    requireThat(info.guid === guid && Number.isInteger(info.id) && Array.isArray(info.channels),
      'Firefox add-on identity or developer access could not be verified.')
    const unlisted = info.channels.includes('unlisted')
    report('Firefox ID matched. Listed channel ' + (info.channels.includes('listed') ? 'present' : 'absent') +
      ', unlisted channel ' + (unlisted ? 'present' : 'absent') +
      ', disabled ' + (info.is_disabled === true ? 'yes' : info.is_disabled === false ? 'no' : 'unknown') + '.')
    if (!version) return
    requireThat(AMO_CHANNEL === 'unlisted' && unlisted && info.latest_unlisted_version?.version &&
      info.is_disabled === false, 'Firefox needs a confirmed, existing unlisted channel. No changes to listing visibility.')
    higher(version, info.latest_unlisted_version.version)
    higher(version, info.latest_listed_version?.version)
    return info
  }
  return {
    check,
    async submit(files, info) {
      const form = new FormData()
      form.set('channel', 'unlisted')
      form.set('upload', new Blob([files.firefox], { type: 'application/zip' }), 'winterlock.zip')
      const { uuid } = await call('upload', amoApi + '/upload/', { method: 'POST', body: form })
      requireThat(/^[a-f0-9-]{32,36}$/i.test(uuid), 'Unexpected Mozilla upload identifier.')
      const poll = amoApi + '/upload/' + uuid + '/?full_check=true&addon=' + info.id
      let result = await call('validation', poll)
      for (let i = 0; !result.processed && i < 60; i++) {
        await wait(5000)
        result = await call('validation', poll)
      }
      requireThat(result.uuid === uuid && result.processed === true && result.valid === true &&
        result.channel === 'unlisted' && result.submitted === false && result.version === files.version,
        'Firefox validation failed or channel/version mismatch. Inspect the upload in AMO.')
      const current = await check(files.version)
      requireThat(current.id === info.id, 'Firefox add-on changed during validation.')
      const version = new FormData()
      version.set('upload', uuid)
      version.set('source', new Blob([files.source], { type: 'application/zip' }), 'winterlock-source.zip')
      version.set('approval_notes', files.reviewer)
      const created = await call('version creation', addon + 'versions/', { method: 'POST', body: version })
      requireThat(created.version === files.version && created.channel === 'unlisted' && Number.isInteger(created.id),
        'Unexpected Firefox submission response. Inspect AMO before retrying.')
      report('Firefox ' + files.version + ' submitted for unlisted signing with reviewer source.')
      // AMO requires a separate JSON request for translated fields after the multipart source upload.
      await call('release notes (version already submitted)', addon + 'versions/' + created.id + '/', {
        method: 'PATCH', type: 'application/json', body: JSON.stringify({ release_notes: { 'en-US': files.notes } }),
      })
      report('Firefox release notes added.')
    },
  }
}

export async function run(operation, env, files, wait = sleep) {
  requireThat(/^(check|submit)-(both|chrome|firefox)$/.test(operation), 'Unknown store operation.')
  const submit = operation.startsWith('submit-')
  requireThat(!submit || files?.version, 'Missing tested candidate.')
  const stores = []
  if (!operation.endsWith('-firefox')) stores.push(chromeStore(env, wait))
  if (!operation.endsWith('-chrome')) stores.push(firefoxStore(env, wait))
  // Check every selected destination before the first write. Store APIs are not transactional.
  const states = await Promise.all(stores.map(s => s.check(submit ? files.version : undefined)))
  if (submit) for (const [i, store] of stores.entries()) await store.submit(files, states[i])
}

if (import.meta.main) {
  try {
    const { OPERATION, RUNNER_TEMP } = process.env
    const files = OPERATION?.startsWith('submit-') ? candidate(join(RUNNER_TEMP, 'candidate'), process.env) : null
    await run(OPERATION, process.env, files)
  } catch (error) {
    console.error(error instanceof Stop ? error.message :
      'Could not verify the artifact or complete a store request. Inspect both dashboards before retrying.')
    process.exitCode = 1
  }
}
