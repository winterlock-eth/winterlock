// Keep the manager worker entry point with the routes that use it. A release
// build with those routes disabled must not package the development worker.
import { keySession } from './client'

export const flatManagerSession = () => keySession(new Worker(new URL('./flat-manager-worker.ts', import.meta.url), { type: 'module' }))
