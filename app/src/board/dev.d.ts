// The relayer's origin from RELAYER_URL at build time, or '' (vite.config.ts, src/lib/relayer.ts).
declare const __DEFAULT_RELAYER__: string

// The chains CHAINS_ON switched on at build time, besides those on by default (vite.config.ts,
// src/lib/chains.ts).
declare const __CHAINS_ON__: number[]

// Verified mainnets in a production build, otherwise none (scripts/build-networks.ts).
declare const __MAINNETS_ON__: number[]
declare const __PRODUCTION_NETWORKS__: boolean

// Safe 1.4.1 runtime pins, set only in the opt-in local wallet build.
declare const __LOCAL_SAFE_PINS__: Record<string, string> | null
