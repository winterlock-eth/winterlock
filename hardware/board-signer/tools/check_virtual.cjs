// Exercise the generated WASM interface: other data in the partition, an erase, a setup, a key made
// for a signer request, a restart.
const assert = require('node:assert/strict')
const { resolve } = require('node:path')
const { VirtualBoard } = require(resolve(process.argv[2]))
const vectors = require('../logic/tests/vectors/frames.json')
const packet = type => Buffer.from(vectors.frames.find(f => f.type === type).frame, 'hex')
const [STATUS, SETUP, CANCEL, SIGN, ENROL] = [0x01, 0x02, 0x08, 0x10, 0x11]
const [RIGHT, BOTH] = [2, 3]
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
  assert.deepEqual([boot[5], boot[12]], [0xa0, 8])
  board.receive(packet(STATUS))
  assert.deepEqual(sent.shift().subarray(12, -4), boot.subarray(12, -4))
  return { board, state: boot[14 + boot[13]] }
}

// each digit starts at a random one
function pin(board) {
  for (const item of ['[2]', '[0]', '[2]', '[6]', '[OK]']) {
    while (!board.text().includes(item)) board.button(RIGHT)
    board.button(BOTH)
  }
}

function refused(board, type, code) {
  board.receive(packet(type))
  const error = sent.shift()
  assert.deepEqual([error[5], error[12]], [0x8f, code])
}

// approves the review on the screen: to its last page, then both buttons
function approve(board) {
  while (!/hold both: approve$/.test(board.text())) board.button(RIGHT)
  board.button(BOTH)
  const reply = sent.shift()
  assert.equal(reply[5], 0x90)
  return reply.subarray(12, -4)
}

// another firmware's data: nothing changes it but an erase confirmed twice
let { board, state } = start()
assert.equal(state, 4)
assert.match(board.text(), /Other data stored/)
board.receive(packet(STATUS).subarray(0, 13))
board.stalled()
for (const type of [0x55, 0x70, 0x71]) refused(board, type, 1)
for (const type of [SETUP, SIGN, ENROL]) refused(board, type, 14)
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

// a setup, then a key for the shared vector's enrolment
board.button(RIGHT)
refused(board, ENROL, 6)
board.receive(packet(SETUP))
board.button(RIGHT)
board.button(RIGHT)
pin(board)
pin(board)
assert.equal(sent.shift()[5], 0x88)
assert.deepEqual([store(board), board.unlocked()], [[0], true])
refused(board, SIGN, 10)
board.receive(packet(ENROL))
assert.match(board.text(), /New payment key/)
const reply = approve(board)
assert.deepEqual([reply.length, reply.subarray(0, 5).toString('latin1')], [4 + 1 + 32 + 32 + 6812, 'WLA1\x09'])
assert.match(board.text(), /Key check code/)
assert.deepEqual(store(board), [1, 2, 3])
board.free()

// a restart from the stored sectors: locked, then the same request gives the same reply
;({ board, state } = start())
assert.deepEqual([state, board.unlocked()], [1, false])
refused(board, ENROL, 5)
pin(board)
board.receive(packet(ENROL))
assert.match(board.text(), /Same key again/)
assert.deepEqual(approve(board), reply)
// the check code stays until the user has left it; then a request that the computer gives up does
refused(board, ENROL, 4)
board.button(RIGHT)
board.button(RIGHT)
board.receive(packet(ENROL))
board.receive(packet(CANCEL))
const [given, done] = [sent.shift(), sent.shift()]
assert.deepEqual([given[5], given[12], done[5]], [0x8f, 9, 0x88])
board.button(RIGHT)
refused(board, ENROL, 4)
assert.match(board.text(), /Cancelled/)
board.button(BOTH)
assert.match(board.text(), /Winterlock/)
// a frame that names more than a board takes: the error has its id
const head = Buffer.from(packet(STATUS).subarray(0, 12))
head.writeUInt16BE(77, 6)
head.writeUInt16BE(16385, 8)
let crc = 0xffff
for (const b of head.subarray(4, 10)) {
  crc ^= b << 8
  for (let k = 0; k < 8; k++) crc = (crc & 0x8000 ? (crc << 1) ^ 0x1021 : crc << 1) & 0xffff
}
head.writeUInt16BE(crc, 10)
board.receive(head)
const error = sent.shift()
assert.deepEqual([error[5], error.readUInt16BE(6), error[12]], [0x8f, 77, 2])
assert.equal(sent.length, 0)
board.free()
console.log('Virtual board passed')
