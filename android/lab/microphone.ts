import { AudioReceiver } from './audio'
const workletUrl = new URL('./microphone.worklet.js', import.meta.url).href

// One capture per attempt. Processing happens locally, with no recording or playback.
// The caller aborts on completion, failure, user cancellation or route change.
export async function listen(
  signal: AbortSignal,
  progress: (have: number, need: number) => void,
  complete: (bytes: Uint8Array) => void,
  fail: (why: string) => void,
) {
  if (signal.aborted) return
  const context = new AudioContext({ sampleRate: 48000 })
  let stream: MediaStream | undefined
  let tap: AudioWorkletNode | undefined
  const stop = () => {
    for (const track of stream?.getTracks() ?? []) track.stop()
    tap?.port.close()
    tap?.disconnect()
    void context.close()
  }
  signal.addEventListener('abort', stop, { once: true })
  await context.resume()
  if (signal.aborted) return
  await context.audioWorklet.addModule(workletUrl)
  if (signal.aborted) return
  stream = await navigator.mediaDevices.getUserMedia({
    video: false,
    audio: { channelCount: 1, autoGainControl: false, echoCancellation: false, noiseSuppression: false },
  })
  // Permission can arrive after Stop, even after the whole screen is gone.
  if (signal.aborted) {
    for (const track of stream.getTracks()) track.stop()
    return
  }
  const track = stream.getAudioTracks()[0]
  if (track?.readyState !== 'live') throw new Error('No microphone')
  track.onended = () => fail('The microphone disconnected. Reconnect it and try again.')
  const receiver = new AudioReceiver(context.sampleRate, progress, complete)
  tap = new AudioWorkletNode(context, 'winterlock-microphone', { channelCount: 1, channelCountMode: 'explicit', outputChannelCount: [1] })
  tap.onprocessorerror = () => fail('The microphone stopped. Try again.')
  tap.port.onmessage = (event: MessageEvent<Float32Array>) => {
    if (signal.aborted) return
    try {
      receiver.push(event.data)
    } catch {
      fail('Couldn’t read this audio. Try playing it again from the start.')
    }
  }
  context.createMediaStreamSource(stream).connect(tap).connect(context.destination)
}
