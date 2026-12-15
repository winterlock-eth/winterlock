// Exercise the generated WASM interface with an isolated, synthetic partition.
const assert = require('node:assert/strict')
const { resolve } = require('node:path')
const { VirtualBoard } = require(resolve(process.argv[2]))
const vectors = require('../logic/tests/vectors/frames.json')
const packet = type => Buffer.from(vectors.frames.find(f => f.type === type).frame, 'hex')
const sent = []
const host = {
  send(bytes) { sent.push(Buffer.from(bytes)) },
  show(pixels, text) {
    assert.equal(pixels.length, 1024)
    assert.ok(text.length)
  },
}
const image = new Uint8Array(VirtualBoard.partition_size()).fill(0xff)
const last = image.length / VirtualBoard.sector_size() - 1
image[image.length - 1] = 0x7f

for (let run = 0; run < 2; run++) {
  const board = new VirtualBoard(host, image)
  const boot = sent.shift()
  assert.equal(boot[5], 0xa0)
  assert.equal(boot[12], 0)
  assert.equal(boot.at(-5), 1)
  assert.equal(board.unlocked(), false)
  assert.match(board.text(), /Signing disabled/)
  assert.equal(board.pixels().length, 1024)
  board.receive(packet(1).subarray(0, 13))
  board.stalled()
  board.receive(packet(1))
  assert.deepEqual(sent.shift().subarray(12, -4), boot.subarray(12, -4))
  for (const type of [0x55, 0x70, 0x71]) {
    board.receive(packet(type))
    const error = sent.shift()
    assert.equal(error[5], 0x8f)
    assert.equal(error[12], 1)
  }
  board.button(2)
  board.button(3)
  assert.match(board.text(), /Last warning/)
  board.receive(packet(8))
  assert.equal(sent.shift()[5], 0x88)
  board.button(3)
  assert.equal(board.take_dirty().length, 0)
  assert.equal(board.sector(last).at(-1), 0x7f)
  assert.equal(sent.length, 0)
  if (run === 1) {
    for (const button of [2, 3, 3]) board.button(button)
    assert.deepEqual([...board.take_dirty()], [0, last])
    assert.equal(board.take_dirty().length, 0)
    assert.equal(board.sector(last).at(-1), 0xff)
    assert.match(board.text(), /Storage empty/)
  }
  board.free()
}
console.log('Virtual diagnostic board passed')
