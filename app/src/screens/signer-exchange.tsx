import { useEffect, useRef, useState } from 'preact/hooks'
import { Refused } from '../lib/keylog'
import { type PhoneAsk, exchanges } from '../lib/signer-exchange'
import type { SignerReply } from '../lib/signer-request'
import { ErrorLine, Panel, Qr } from '../ui'
import { CodeReader } from './reader'

/** How long each code shows, as on the phone. */
const CODE_MS = 250

interface Scan {
  ask: PhoneAsk
  finish(reply?: SignerReply): void
}

// Mounted within VaultGate. Changing routes, locking, or dismissing the modal cancels the exchange.
export function SignerExchange(props: { db: IDBDatabase }) {
  const [scan, setScan] = useState<Scan | null>(null)
  useEffect(() => {
    let pending: Scan | null = null
    exchanges.set(props.db, ask => new Promise((resolve, reject) => {
      if (pending) throw new Refused('Finish the open phone request first.')
      pending = {
        ask,
        finish(reply) {
          if (pending?.ask !== ask) return
          pending = null
          setScan(null)
          if (reply) resolve(reply)
          else reject(new Refused('Phone request cancelled. Nothing submitted.'))
        },
      }
      setScan(pending)
    }))
    return () => {
      exchanges.delete(props.db)
      pending?.finish()
    }
  }, [props.db])
  return scan && <PhoneScan scan={scan} />
}

function PhoneScan({ scan }: { scan: Scan }) {
  const dialog = useRef<HTMLDialogElement>(null)
  const [progress, setProgress] = useState('')
  const [error, setError] = useState<string | null>(null)
  useEffect(() => { dialog.current?.showModal() }, [])
  function refused(e: Error) {
    setProgress('')
    setError(e.message)
  }
  function take(text: string) {
    try {
      const { have, of, done } = scan.ask.take(text)
      setProgress(done ? 'Checking the reply' : `${have} of ${of} parts`)
      if (done) {
        setError(null)
        scan.ask.check().then(scan.finish, refused)
      }
      return done
    } catch (e) {
      // a whole reply that isn't this request's: said until another one is in, while the phone's
      // code goes round again
      if (!(e instanceof Refused)) throw e
      refused(e)
      return false
    }
  }
  return (
    <dialog ref={dialog} onCancel={() => scan.finish()} class="companion-dialog" aria-label="Offline phone">
      <div class="body">
        <Panel title="Sign on the phone">
          <p>Scan this code with the offline phone. Check the request there, then scan its reply here.</p>
          <RequestCode ask={scan.ask} />
        </Panel>
        <CodeReader what="the phone’s reply" onText={take} progress={progress} testid="signer-reader" />
        <ErrorLine error={error} />
        <div class="actions">
          <button type="button" class="btn btn--secondary" data-testid="signer-cancel" onClick={() => scan.finish()}>
            Cancel
          </button>
        </div>
      </div>
    </dialog>
  )
}

/** The request's codes, one after another without an end. */
function RequestCode({ ask }: { ask: PhoneAsk }) {
  const [text, setText] = useState(() => ask.next())
  useEffect(() => {
    const timer = setInterval(() => setText(ask.next()), CODE_MS)
    return () => clearInterval(timer)
  }, [ask])
  return (
    <div class="qr-box" data-testid="signer-request" data-value={text}>
      <Qr text={text} alphanumeric label="Signing request for the offline phone" />
    </div>
  )
}
