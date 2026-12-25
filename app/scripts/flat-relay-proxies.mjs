// The two loopback proxies between a test's side panel and its endpoints: one passes only RPC
// reads, so the panel never writes to the chain itself, the other can withhold or drop one relayer
// response. Used by flat-relay-extension.mjs and flat-relay-phone.mjs.
import { once } from 'node:events'
import { createServer } from 'node:http'

// Reads only. The relayer signs and sends from its own accounts.
const READS = new Set(['web3_clientVersion', 'eth_chainId', 'eth_getCode', 'eth_call', 'eth_blockNumber',
  'eth_getBalance', 'eth_getStorageAt', 'eth_gasPrice', 'eth_getBlockByNumber', 'eth_getBlockByHash',
  'eth_getTransactionByHash', 'eth_getTransactionReceipt', 'eth_getLogs', 'eth_estimateGas', 'eth_feeHistory',
  'eth_maxPriorityFeePerGas'])
const SKIP = new Set(['host', 'connection', 'content-length', 'content-encoding', 'transfer-encoding', 'keep-alive'])
const CORS = { 'access-control-allow-origin': '*', 'content-type': 'application/json' }

async function forward(target, req, body) {
  const headers = Object.fromEntries(Object.entries(req.headers).filter(([k]) => !SKIP.has(k)))
  const response = await fetch(target + req.url, {
    method: req.method, headers, redirect: 'manual', body: req.method === 'POST' ? body : undefined,
  })
  return {
    status: response.status,
    headers: Object.fromEntries([...response.headers].filter(([k]) => !SKIP.has(k))),
    body: Buffer.from(await response.arrayBuffer()),
  }
}

function reply(res, { status, headers, body }) {
  res.writeHead(status, headers)
  res.end(body)
}

const lost = error => ({ status: 503, headers: CORS, body: JSON.stringify({ error }) })

async function proxy(failures, handle) {
  const sockets = new Set()
  const server = createServer(async (req, res) => {
    try {
      const chunks = []
      for await (const chunk of req) chunks.push(chunk)
      await handle(req, Buffer.concat(chunks), res)
    } catch (e) {
      failures.push('Proxy: ' + e.message)
      res.destroy()
    }
  })
  server.on('connection', socket => {
    sockets.add(socket)
    socket.on('close', () => sockets.delete(socket))
  })
  server.listen(0, '127.0.0.1')
  await once(server, 'listening')
  return {
    url: 'http://127.0.0.1:' + server.address().port,
    close() {
      for (const socket of sockets) socket.destroy()
      return new Promise(resolve => server.close(resolve))
    },
  }
}

/** `posts`: relayer POSTs the panel made, with path, exact body, and the relayer's answer if it got
 * the request. `plan`: one-time handling of the next POST to a path: `lose` the answer, `hold` it,
 * or `drop` the request. `more`: read-only methods to pass beside READS. */
export async function relayProxies(rpc, relayer, more = []) {
  const posts = []
  const plan = new Map()
  const failures = []
  const state = { posts, plan, failures, reads: 0 }
  const rpcProxy = await proxy(failures, async (req, body, res) => {
    if (req.method === 'POST') {
      for (const { method } of [JSON.parse(String(body))].flat()) {
        if (!READS.has(method) && !more.includes(method)) {
          failures.push('Unexpected browser RPC ' + method)
          return res.destroy()
        }
        state.reads++
      }
    }
    reply(res, await forward(rpc, req, body))
  })
  const relayProxy = await proxy(failures, async (req, body, res) => {
    const path = new URL(req.url, relayer).pathname
    // Preflight requests pass. Only the POST itself takes the planned action.
    const action = req.method === 'POST' ? plan.get(path) : undefined
    if (action) plan.delete(path)
    const post = { path, body: String(body) }
    if (req.method === 'POST') posts.push(post)
    if (action === 'drop') return reply(res, lost('Lost before delivery'))
    const answer = await forward(relayer, req, body)
    if (req.method === 'POST') Object.assign(post, { status: answer.status, json: JSON.parse(String(answer.body)) })
    if (action === 'lose') return reply(res, lost('Lost ' + path + ' response'))
    if (action === 'hold') return // Closed with the browser.
    reply(res, answer)
  })
  return Object.assign(state, {
    rpc: rpcProxy.url, relay: relayProxy.url,
    async close() {
      await relayProxy.close()
      await rpcProxy.close()
    },
  })
}
