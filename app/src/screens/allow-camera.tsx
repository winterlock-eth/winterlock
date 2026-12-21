// The extension's camera window (lib/extension.ts): a side panel shows no permission prompt, so the
// panel opens this page, which asks for the camera on the member's click, tells the panel, and closes.

import { useState } from 'preact/hooks'
import { closeThisWindow, tellCameraAllowed } from '../lib/extension'

export function AllowCamera() {
  const [err, setErr] = useState<string | null>(null)
  async function allow() {
    setErr(null)
    try {
      const s = await navigator.mediaDevices.getUserMedia({ video: true, audio: false })
      for (const t of s.getTracks()) t.stop()
      await tellCameraAllowed()
      await closeThisWindow()
    } catch (e) {
      setErr((e as Error).message)
    }
  }
  return (
    <main class="screen" data-testid="allow-camera">
      <div class="body">
        <h1>Allow the camera</h1>
        <p>The side panel reads your signer phone’s QR codes with the camera. The browser asks here whether Winterlock may use it, and this window then closes.</p>
        <button class="btn btn--primary" type="button" data-testid="allow-camera-button" onClick={allow}>
          Allow the camera
        </button>
        {err && (
          <p class="error" role="alert" data-testid="error">
            {err}
          </p>
        )}
      </div>
    </main>
  )
}
