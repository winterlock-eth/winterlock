// Exercise the generated WASM interface: other data in the partition, an erase, a setup, a restart.
const assert = require('node:assert/strict')
const { resolve } = require('node:path')
const { VirtualBoard } = require(resolve(process.argv[2]))
const vectors = require('../logic/tests/vectors/frames.json')
const packet = type => Buffer.from(vectors.frames.find(f => f.type === type).frame, 'hex')
const [STATUS, SETUP, CANCEL] = [0x01, 0x02, 0x08]
const [LEFT, RIGHT, BOTH] = [1, 2, 3]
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

function store(board) {
  const dirty = [...board.take_dirty()]
  for (const i of dirty) image.set(board.sector(i), i * VirtualBoard.sector_size())
  return dirty
}

// the state in a STATUS or BOOTED frame: after the level and the version text
function start() {
  const board = new VirtualBoard(host, image)
  const boot = sent.shift()
  assert.deepEqual([boot[5], boot[12]], [0xa0, 7])
  board.receive(packet(STATUS))
  assert.deepEqual(sent.shift().subarray(12, -4), boot.subarray(12, -4))
  return { board, state: boot[14 + boot[13]] }
}

function pin(board) {
  for (const digit of [2, 0, 2, 6]) {
    for (let i = 0; i < digit; i++) board.button(RIGHT)
    board.button(BOTH)
  }
  board.button(LEFT)
  board.button(BOTH)
}

// another firmware's data: nothing changes it but an erase confirmed twice
let { board, state } = start()
assert.equal(state, 4)
assert.match(board.text(), /Other data stored/)
board.receive(packet(STATUS).subarray(0, 13))
board.stalled()
for (const [type, code] of [[0x55, 1], [0x70, 1], [0x71, 1], [0x74, 1], [SETUP, 14]]) {
  board.receive(packet(type))
  const error = sent.shift()
  assert.deepEqual([error[5], error[12]], [0x8f, code])
}
board.button(RIGHT)
board.button(BOTH)
assert.match(board.text(), /Last warning/)
board.receive(packet(CANCEL))
assert.equal(sent.shift()[5], 0x88)
board.button(BOTH)
assert.deepEqual(store(board), [])
for (const button of [RIGHT, BOTH, BOTH]) board.button(button)
assert.deepEqual(store(board), [0, last])
assert.match(board.text(), /Erased/)

// a setup: the key's answer, then its check code
board.button(RIGHT)
board.receive(packet(SETUP))
board.button(RIGHT)
board.button(RIGHT)
pin(board)
pin(board)
const key = sent.shift()
assert.deepEqual([key[5], key.length], [0x82, 12 + 41 + 4])
assert.match(board.text(), /Key check code/)
assert.deepEqual(store(board), [0, 1, 2])
assert.equal(board.unlocked(), true)
board.free()

// a restart from the stored sectors: locked, then the same key behind the PIN
;({ board, state } = start())
assert.deepEqual([state, board.unlocked()], [1, false])
pin(board)
assert.equal(board.unlocked(), true)
board.receive(packet(STATUS))
assert.ok(sent.shift().includes(key.subarray(13, 53)))
assert.equal(sent.length, 0)
board.free()
console.log('Virtual board passed')
