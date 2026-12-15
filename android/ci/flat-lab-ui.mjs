const el = id => document.getElementById(id)
const paymentSteps = ['pay', 'retry', 'hold', 'cancel']
const browserActions = {
  pay: ['Sign and send 1 wei', 'Pairing succeeded. Check the recipient, amount and nonce before signing. The lab will simulate and execute the payment locally.'],
  retry: ['Repeat the signature', 'The 1 wei payment succeeded. The lab will compare the signed bytes without sending a second payment.'],
  hold: ['Sign and hold 3 wei', 'The retry matched exactly. The lab will simulate the new payment and hold it for the cancellation test.'],
  cancel: ['Sign and send cancellation', 'The 3 wei payment passed simulation. Send 0 wei to the Safe itself at the same nonce. The lab will execute the cancellation and check that the held payment now fails.'],
}
const copy = {
  material: ['Connect the phone manager', 'On the offline test phone choose “Make new words” and select where payments will be signed. Finish the paper backup check. Choose Listen for audio here, then Play audio on the phone to share the public setup.'],
  preparing: ['Setting up the local Safe…', 'Keep the phone open while the local chain registers your manager key.'],
  tree: ['Create a payment key in this browser', 'The phone holds the manager key. This tab will create a fresh D6 payment key and share its public commitment for the pairing request.'],
  pair: ['Pair and enable payments', 'Compare the profile and all five values with the phone. Approval enables D6 and grants this payment key access to Safe nonces 0 and 1. No ETH moves. Listen for both approvals in one reply, up to 5 minutes.'],
  pay: ['Pay 1 wei', 'Check the recipient, amount and nonce on the phone. After you send the signature here, the lab will simulate and execute this payment on the local chain.'],
  retry: ['Repeat the signed reply', 'The 1 wei payment succeeded. Scan the same request again and check that the phone shows a repeat. The lab compares the signed bytes without sending a second payment.'],
  hold: ['Sign and hold 3 wei', 'The retry matched exactly. Approve this new payment on the phone. The lab will simulate it and hold the signed reply for the cancellation test.'],
  cancel: ['Cancel the held payment', 'The 3 wei payment passed simulation. Confirm the cancellation on the phone. This sends 0 wei to the Safe itself at the same nonce. The lab will execute it and check that the held payment now fails.'],
  checking: ['Checking the local chain…', 'You can stop playback on the phone.'],
  done: ['Rehearsal complete', 'The recipient gained exactly 1 wei. The repeated reply matched byte for byte. The cancellation executed and the held 3 wei payment failed simulation. Both nonces are used.'],
  failed: ['Local rehearsal stopped', 'Do not reuse this phone key.'],
}
let step, current, capture, browserKey, submitting = false

function stop() {
  capture?.abort()
  capture = undefined
  el('stop').hidden = el('meter').hidden = true
  el('listen').hidden = el('manual').hidden = false
  el('status').textContent = ''
}
function render(data) {
  if (data.step === step) return
  stop()
  step = data.step
  current = data
  const browser = data.cold === false
  const action = browser && browserActions[step]
  const stages = ['material', ...(browser ? ['tree'] : []), 'pair', ...paymentSteps]
  const i = stages.indexOf(step)
  el('steps').replaceChildren(...stages.map((_, n) => {
    const bar = document.createElement('span')
    if (step === 'done' || n < i) bar.className = 'past'
    if (n === i) bar.className = 'active'
    return bar
  }))
  const profile = data.cold ? 'Both keys on this phone' : 'Only manager on phone'
  el('phase').textContent = i < 0 || step === 'material' ? 'Offline signing' : profile + ' · Step ' + (i + 1) + ' of ' + stages.length
  el('title').textContent = copy[step][0]
  el('guide').textContent = (action || copy[step])[1]
  el('error').textContent = data.error ?? ''
  el('hex').value = ''
  el('manual').open = false
  el('warning').hidden = !browser || i < 0
  el('create-tree').hidden = step !== 'tree'
  el('approve').hidden = !action
  if (action) el('approve').textContent = action[0]
  const needsKey = browser && (step === 'pair' || action)
  const missing = needsKey && browserKey !== data.material
  if (missing) el('error').textContent = 'This payment key is unavailable here. Return to the tab that created it.'
  el('approve').disabled = !!missing
  el('receive').hidden = i < 0 || step === 'tree' || !!action || !!missing
  el('scan').hidden = !data.request || !!action || !!missing
  if (!el('scan').hidden) el('qr').src = step + '.svg'
  else el('qr').removeAttribute('src')
  const fields = el('fields')
  fields.replaceChildren()
  function field(name, value) {
    const label = document.createElement('dt')
    const text = document.createElement('dd')
    label.textContent = name
    text.textContent = value
    fields.append(label, text)
  }
  if (data.valueWei !== undefined) {
    field('Amount · Safe nonce', data.valueWei + ' wei · ' + data.nonce)
    field('Recipient', data.recipient)
    field('Call', 'ETH only · Empty data · No refund')
  }
  if (data.finalNonce) field('Final Safe nonce', data.finalNonce)
  if (data.safe) {
    field('Safe', data.safe)
    field('Owner', data.owner)
    if (step === 'pair' || step === 'tree') field('Manager public key', '0x' + data.manager)
    if (step === 'pair') field('D6 payment key · Public tree material', '0x' + data.material)
    if (data.registration) field('Registration fingerprint', '0x' + data.registration)
  }
}

// Only an explicit click may create a browser tree or sign with it. Reuse an
// already created commitment if its POST was interrupted. Never mint a new
// tree to replace a missing signing key during the same rehearsal.
async function useBrowser(button) {
  const review = current
  button.disabled = true
  el('working').textContent = review.step === 'tree' ? 'Creating payment key…' : 'Checking and signing…'
  el('error').textContent = ''
  try {
    const { createTree, approveTransaction } = await import('./hot.js')
    if (current !== review) return
    let hex
    if (review.step === 'tree') {
      browserKey ??= await createTree(review)
      hex = browserKey
    } else {
      if (!browserKey || browserKey !== review.material) throw new Error('Missing payment key')
      hex = await approveTransaction(review)
    }
    if (current === review) await submit(hex)
  } catch {
    el('error').textContent = 'Could not use the payment key in this tab. Check the original tab and the current request.'
  } finally {
    button.disabled = false
    el('working').textContent = ''
  }
}
el('create-tree').onclick = event => useBrowser(event.currentTarget)
el('approve').onclick = event => useBrowser(event.currentTarget)

async function submit(hex) {
  if (submitting) return
  stop()
  submitting = true
  el('submit').disabled = el('listen').disabled = true
  el('error').textContent = ''
  el('status').textContent = 'Checking reply…'
  try {
    const reply = await fetch('reply', {
      method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ step, hex }),
    })
    if (!reply.ok) el('error').textContent = (await reply.json()).error
  } catch {
    el('error').textContent = 'Lost connection to the local lab. Check the current step before retrying.'
  } finally {
    submitting = false
    el('submit').disabled = el('listen').disabled = false
    el('status').textContent = ''
  }
}

el('listen').onclick = async () => {
  stop()
  capture = new AbortController()
  const { signal } = capture
  el('listen').hidden = el('manual').hidden = true
  el('stop').hidden = false
  el('error').textContent = ''
  el('status').textContent = 'Opening microphone…'
  const fail = message => {
    if (signal.aborted) return
    stop()
    el('error').textContent = message
  }
  try {
    const { listen } = await import('./microphone.js')
    await listen(signal, (have, need) => {
      if (signal.aborted) return
      el('meter').hidden = false
      el('meter').max = need
      el('meter').value = have
      el('status').textContent = have + ' of ' + need + ' packets. Keep listening and replay the same reply if needed.'
    }, bytes => {
      if (!signal.aborted) void submit(Array.from(bytes, b => b.toString(16).padStart(2, '0')).join(''))
    }, fail)
    if (!signal.aborted) el('status').textContent = 'Listening · Tap Play audio on the phone.'
  } catch {
    fail('Could not open the microphone. Check browser permissions and try again.')
  }
}
el('submit').onclick = () => submit(el('hex').value.trim())
el('stop').onclick = stop
window.addEventListener('pagehide', stop)
async function poll() {
  try {
    const result = await fetch('state')
    if (!result.ok) throw new Error()
    render(await result.json())
  } catch {
    render({ step: 'failed', error: 'Lost connection to the local lab. Check that the server is running.' })
  }
  setTimeout(poll, 750)
}
void poll()
