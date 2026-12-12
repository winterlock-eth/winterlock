import { test } from './fixtures'
import { companionJourney } from './companion'
import { havePhone } from './admin'
import { haveRelayerBuild } from './relayer'

test('one pairing approval prepares payments and the first send skips phone enrollment after reload', async ({ page, baseURL }) => {
  test.skip(!havePhone() || !haveRelayerBuild(), 'needs the phone and relayer builds')
  await companionJourney(page, baseURL!)
})

test('separate phone pairing still enrolls during the first transfer', async ({ page, baseURL }) => {
  test.skip(!havePhone() || !haveRelayerBuild(), 'needs the phone and relayer builds')
  await companionJourney(page, baseURL!, 'separate')
})
