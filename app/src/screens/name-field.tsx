// A Safe's name, needed to go on (design/components.css, 4, .field--missing; Max, 17 Dec, Q243): the
// way on stays enabled, and a tap on it while the name is empty marks the field missing: the screen
// to the top, the field's edge and label in the danger colour, "Enter Name" for "Name", one shake
// and focus in it. Typing a name takes it away. Adding a Safe (join.tsx) and a rename in the
// account menu (switcher.tsx) use it.

import type { RefObject } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import { NAME_MAX } from '../lib/recipients'

export const NAME_TEXTS = { missing: 'Enter Name' }

/** Whether `name` names the Safe: anything but spaces. */
export const hasName = (name: string) => name.trim() !== ''

/** A name's field marked missing or not, and its elements. */
export interface Missing {
  missing: boolean
  field: RefObject<HTMLLabelElement>
  input: RefObject<HTMLInputElement>
  /** a tap on the way on with the name empty; `top`: the screen scrolls to the top first */
  flag: (top: boolean) => void
  clear: () => void
}

/** The state of a name's field the next step needs. Each tap shakes it anew: the shake's class is
 * set again on the element after the render, so a render never takes it off midway. */
export function useMissing(): Missing {
  const field = useRef<HTMLLabelElement>(null)
  const input = useRef<HTMLInputElement>(null)
  const [missing, setMissing] = useState(false)
  const [tap, setTap] = useState({ n: 0, top: false })
  useEffect(() => {
    if (!tap.n) return
    // smoothly, or at once with reduced motion (design/base.css)
    if (tap.top) scrollTo({ top: 0 })
    const el = field.current
    if (el) {
      el.classList.remove('is-shaking')
      void el.offsetWidth
      el.classList.add('is-shaking')
    }
    input.current?.focus({ preventScroll: tap.top })
  }, [tap])
  return {
    missing,
    field,
    input,
    flag: (top) => {
      setMissing(true)
      setTap((t) => ({ n: t.n + 1, top }))
    },
    clear: () => setMissing(false),
  }
}

/** A Safe's name: `label` over the field, "Enter Name" in its place while it is missing, and
 * `hint` under it. */
export function NameField(props: { label: string; hint?: string; placeholder: string; value: string; onValue: (v: string) => void; need: Missing; testid: string }) {
  const { need } = props
  return (
    <label ref={need.field} class={need.missing ? 'field field--missing' : 'field'} onAnimationEnd={(e) => e.currentTarget.classList.remove('is-shaking')}>
      <span class="field__label">{need.missing ? NAME_TEXTS.missing : props.label}</span>
      <input
        ref={need.input}
        class="input"
        data-testid={props.testid}
        maxLength={NAME_MAX}
        placeholder={props.placeholder}
        autocomplete="off"
        aria-invalid={need.missing || undefined}
        value={props.value}
        onInput={(e) => {
          const v = (e.target as HTMLInputElement).value
          if (hasName(v)) need.clear()
          props.onValue(v)
        }}
      />
      {props.hint && <span class="field__hint">{props.hint}</span>}
    </label>
  )
}
