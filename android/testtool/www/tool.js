import init, { qrModules, scan } from './pkg/tool.js'

const status = document.querySelector('[role=status]')
const sample = 'WINTERLOCK QR DIAGNOSTIC'
try {
  await init()
  const [width, ...modules] = qrModules(sample)
  const canvas = document.querySelector('canvas')
  const scale = 8
  const side = (width + 8) * scale
  canvas.width = canvas.height = side
  const ctx = canvas.getContext('2d')
  ctx.fillStyle = 'white'
  ctx.fillRect(0, 0, side, side)
  ctx.fillStyle = 'black'
  modules.forEach((dark, i) => {
    if (dark) ctx.fillRect((4 + i % width) * scale, (4 + Math.floor(i / width)) * scale, scale, scale)
  })
  const pixels = ctx.getImageData(0, 0, side, side).data
  const grey = Uint8Array.from({ length: side * side }, (_, i) => pixels[4 * i])
  const codes = scan(grey, side, side)
  if (codes.length !== 1 || codes[0] !== sample) throw new Error('QR mismatch')
  canvas.hidden = false
  status.textContent = 'The decoded text matches the sample.'
} catch {
  status.textContent = 'QR check failed. Check the local WebAssembly build.'
}
