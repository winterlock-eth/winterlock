const el = id => document.getElementById(id)
const stages = ['material', 'bind', 'pay', 'retry', 'hold', 'cancel']
const copy = {
  material: ['Connect a fresh phone key', 'In the offline test app, tap “Create or show test key”. Choose Listen for audio here, then Play audio on the phone. This shares the public tree commitment.'],
  preparing: ['Setting up the local Safe…', 'Keep the phone open while the local chain registers the public key.'],
  bind: ['Bind the phone to this Safe', 'Compare the full registration fingerprint, owner and Safe on both devices before approving. The key covers nonces 0 and 1. No ETH moves. Then send the registration back by audio.'],
  pay: ['Pay 1 wei', 'Check the recipient, amount and nonce on the phone. After you send the signature here, the lab will simulate and execute this payment on the local chain.'],
  retry: ['Repeat the signed reply', 'The 1 wei payment succeeded. Scan the same request again and check that the phone shows a repeat. The lab compares the signed bytes without sending a second payment.'],
  hold: ['Sign and hold 3 wei', 'The retry matched exactly. Approve this new payment on the phone. The lab will simulate it and hold the signed reply for the cancellation test.'],
  cancel: ['Cancel the held payment', 'The 3 wei payment passed simulation. Confirm the cancellation on the phone. This sends 0 wei to the Safe itself at the same nonce. The lab will execute it and check that the held payment now fails.'],
  checking: ['Checking the local chain…', 'You can stop playback on the phone.'],
  done: ['Rehearsal complete', 'The recipient gained exactly 1 wei. The repeated reply matched byte for byte. The cancellation executed and the held 3 wei payment failed simulation. Both nonces are used.'],
  failed: ['Local rehearsal stopped', 'Do not reuse this phone key.'],
}
let step, capture, submitting = false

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
  const i = stages.indexOf(step)
  el('steps').replaceChildren(...stages.map((_, n) => {
    const bar = document.createElement('span')
    if (step === 'done' || n < i) bar.className = 'past'
    if (n === i) bar.className = 'active'
    return bar
  }))
  el('phase').textContent = i < 0 ? 'Offline signing' : 'Step ' + (i + 1) + ' of ' + stages.length
  el('title').textContent = copy[step][0]
  el('guide').textContent = copy[step][1]
  el('error').textContent = data.error ?? ''
  el('hex').value = ''
  el('manual').open = false
  el('receive').hidden = i < 0
  el('scan').hidden = !data.request
  if (data.request) el('qr').src = step + '.svg'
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
    field('Registration fingerprint', '0x' + data.registration)
    if (step === 'bind') field('Public tree commitment', '0x' + data.material)
  }
}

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
