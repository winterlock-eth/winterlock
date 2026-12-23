// Unit tests run in Node: IndexedDB from fake-indexeddb, the core's WebAssembly loaded directly.
import 'fake-indexeddb/auto'

// Node has no matchMedia: every query matches, so motion is reduced and screens change at once
globalThis.matchMedia = (() => ({ matches: true })) as unknown as typeof matchMedia
