// Whether the last input was a key that moves focus or a press: the design system draws focus rings
// and focus looks only for the keys (components.css, the top), as a mouse or touch user finds them a fault.
const KEYS = new Set(['Tab', 'ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight'])

export function trackInput(target: Pick<Document, 'addEventListener' | 'documentElement'> = document) {
  const set = (mode: 'keys' | 'pointer') => { target.documentElement.dataset.input = mode }
  target.addEventListener('keydown', (e) => { if (KEYS.has((e as KeyboardEvent).key)) set('keys') }, true)
  target.addEventListener('pointerdown', () => set('pointer'), true)
}
