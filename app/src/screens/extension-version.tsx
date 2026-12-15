import { buildEnv, buildLine } from '../feedback'
import { CopyButton, Panel } from '../ui'

/** The installed extension's version and build, and the networks it serves (feedback.tsx,
 * buildLine): a line of its own, to select or copy whole, apart from any Safe's version. */
export function ExtensionVersion() {
  const line = buildLine(buildEnv())
  return (
    <Panel title="Extension version" testid="extension-version-panel">
      <div class="addr">
        <div class="addr__row">
          <p class="addr__value" data-testid="extension-version">
            {line}
          </p>
          <CopyButton text={line} testid="extension-version-copy" />
        </div>
      </div>
    </Panel>
  )
}
