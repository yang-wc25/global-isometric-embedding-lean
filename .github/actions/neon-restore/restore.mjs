// Only the three disjoint paths already restored by lean-verify.yml are read.
// A miss or failure leaves that path to the original cache action.
import { appendFileSync } from 'node:fs'
import { restoreCache } from '@actions/cache'

const jobs = [
  ['elan', '~/.elan', process.env.ELAN_KEY, []],
  ['packages', '.lake/packages', process.env.PACKAGES_KEY, []],
  ['build', '.lake/build', process.env.BUILD_KEY, ['ce-build-v1-']]
]

const start = Date.now()
await Promise.all(jobs.map(async ([name, path, primary, prefixes]) => {
  let hit = false
  try {
    if (primary) {
      const key = await restoreCache([path], primary, prefixes)
      hit = key === primary || (key && prefixes.some(prefix => key.startsWith(prefix))) || false
    }
  } catch {
    console.warn('NEON restore failed for ' + name + ', falling back to the original step')
  }
  const elapsed = ((Date.now() - start) / 1000).toFixed(2)
  console.log('NEON restore ' + name + ' hit=' + hit + ' seconds=' + elapsed)
  appendFileSync(process.env.GITHUB_OUTPUT, name + '=' + hit + '\n')
}))
