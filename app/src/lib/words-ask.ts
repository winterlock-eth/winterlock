// The recovery words, typed for one request that the wallet's manager key signs: this browser has
// none of them, or only replaced ones. They go to the manager's worker, which ends after the
// request, and are kept nowhere.
import { type Hex, bytesToHex } from 'viem'
import { SAFE } from './derivation'
import { type Core, Refused } from './keylog'
import { assertUnlocked } from './sealed'

/** `replaced`: this browser has words of the wallet, and they don't manage it any more. */
export interface WordsAsk {
  replaced: boolean
  /** Opens the wallet's manager key from the words typed. Throws a Refused that repeats none of them. */
  take(text: string): Promise<void>
}

/** Shows the question until `take` succeeds. The dialog (screens/words-ask.tsx). */
type Prompt = (ask: WordsAsk) => Promise<void>
export const wordPrompts = new WeakMap<IDBDatabase, Prompt>()

export const WORDS_CLOSED = 'Stopped before you typed your words. Nothing was signed.'

/** Why typed words can't be read, or don't fit. None repeats a word. */
export const WORDS_REFUSED = {
  count: (n: number) => `Recovery words are 12 or 24 words. You typed ${n}.`,
  word: (at: number) => `Word #${at} isn’t a recovery word. Check its spelling.`,
  checksum: 'These words don’t belong together. Check each word and their order.',
  other: 'These words don’t manage your wallet now. If you changed your words, type the new ones.',
}

/** The seed of 12 or 24 typed words. */
export async function typedSeed(manager: Core, text: string): Promise<Uint8Array> {
  try {
    return await manager.call<Uint8Array>('managerSeed', { text })
  } catch (e) {
    const [, code, n] = /\b(count|word|checksum)(?::(\d+))?$/.exec((e as Error).message ?? '') ?? []
    if (code === 'count') throw new Refused(WORDS_REFUSED.count(Number(n)))
    if (code === 'word') throw new Refused(WORDS_REFUSED.word(Number(n)))
    if (code === 'checksum') throw new Refused(WORDS_REFUSED.checksum)
    throw e
  }
}

/** Asks for the words whose manager key is `expected`, opens it in `manager` and gives their seed. */
export async function askWords(db: IDBDatabase, manager: Core, expected: Hex, forgotten: boolean): Promise<Uint8Array> {
  assertUnlocked(db)
  const prompt = wordPrompts.get(db)
  if (!prompt) throw new Refused('Open and unlock the wallet to type your words.')
  let seed: Uint8Array | undefined
  await prompt({
    replaced: !forgotten,
    async take(text) {
      const typed = await typedSeed(manager, text)
      if (bytesToHex(await manager.call<Uint8Array>('openFlatManager', { seed: typed, derivation: SAFE })) !== expected) {
        await manager.call('forget')
        throw new Refused(WORDS_REFUSED.other)
      }
      seed = typed
    },
  })
  assertUnlocked(db)
  if (!seed) throw new Refused(WORDS_CLOSED)
  return seed
}
