// The output buffers stay silent. Only the first channel goes to the local decoder.
class Microphone extends AudioWorkletProcessor {
  samples = new Float32Array(4096)
  used = 0

  process(inputs) {
    const channel = inputs[0]?.[0]
    if (channel) {
      for (const sample of channel) {
        this.samples[this.used++] = sample
        if (this.used === this.samples.length) {
          this.port.postMessage(this.samples)
          this.used = 0
        }
      }
    }
    return true
  }
}

registerProcessor('winterlock-microphone', Microphone)
