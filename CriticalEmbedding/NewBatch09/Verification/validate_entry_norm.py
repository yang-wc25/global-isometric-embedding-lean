#!/usr/bin/env python3
"""Reconcile all three archived entry-norm attempts with their exact original sources."""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import sha, uncomment
from validate_supported_normal import PACKAGE, check_archive, check_kernel


MODULES = ('BilinearEntryNorms', 'BilinearEntryLower', 'ShapeEntryReserve',
           'ShapeFloorCoefficients', 'EntryNormChecks')
REUSED = {'OrthonormalBasis.norm_dual', 'innerSL_apply_norm',
          'CriticalEmbedding.Installation.FirstJetClass.firstJets',
          'CriticalEmbedding.NewBatch09.inImageNormalCoefficient_weightedJetBound'}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-live-relocation', action='store_true',
                        help='also rehash the historical IR files in the original build workspace')
    args = parser.parse_args()
    first, fail_first = check_archive('entry-norm-first', MODULES, [('lake', 1)])
    second, fail_second = check_archive('entry-norm-second', MODULES, [('lake', 1)])
    receipt, success = check_archive('entry-norm-third', MODULES,
                                     [('lake', 0), *(('strict-' + name, 0) for name in MODULES)])
    logs = PACKAGE / 'Logs'
    differences = [n for n in MODULES if first['source_sha256'][n] != second['source_sha256'][n]]
    verify(differences == ['BilinearEntryLower'] and second['source_sha256'] == receipt['source_sha256'],
           'only the first retry changed one source')
    verify(first['runner_sha256'] == second['runner_sha256'] == receipt['runner_sha256'], 'same runner in all attempts')
    first_error = (logs / 'entry-norm-first/lake.log').read_text()
    verify('BilinearEntryLower.lean:66:81: Type mismatch' in first_error and 'norm_innerSL_le' in first_error,
           'missing scalar field diagnostic')
    verify((logs / 'entry-norm-second/lake.log').read_bytes() == b'', 'second attempt had no raw diagnostic')
    relocation_path = logs / 'entry-norm-cache-relocation.json'
    relocation = read_json(relocation_path)
    files = relocation['files']
    inventory = {item['path']: item for item in files}
    verify(len(files) == len(inventory) == 421 and sum(item['bytes'] for item in files) == 312975775 and
           all(not Path(path).is_absolute() and '..' not in Path(path).parts and re.fullmatch('[0-9a-f]{64}', item['sha256'])
               for path, item in inventory.items()) and relocation['all_content_verified_before_and_after'],
           'historical IR inventory')
    if args.check_live_relocation:
        link, destination = Path(relocation['original_path']), Path(relocation['destination'])
        verify(link.is_symlink() and link.resolve() == destination.resolve(), 'current owned IR link')
        for name, item in inventory.items():
            current = destination / name
            verify(current.is_file() and current.stat().st_size == item['bytes'] and sha(current) == item['sha256'], name)
    result = check_kernel('entry-norm-third', MODULES, REUSED, 6, 0, receipt['source_sha256'])
    checks = uncomment((PACKAGE / 'Normal/EntryNormChecks.lean').read_text())
    verify(len(re.findall(r'^example\b', checks, re.M)) == 3, 'anonymous geometry tests')
    base = {'scope': 'EN1–5', 'base_main': receipt['base_main'], 'passed': True, 'success': success}
    audit = dict(base, failed_attempts=[fail_first, fail_second], changed_first_to_second=differences,
                 changed_second_to_third=[], second_raw_bytes=0, source_sha256=receipt['source_sha256'],
                 cache_relocation={'snapshot_sha256': sha(relocation_path), 'files': len(files),
                                   'bytes': sum(z['bytes'] for z in files)},
                 public_producers=6, public_regressions=0, anonymous_regressions=3,
                 query_count=result['query_count'], lake_jobs=result['lake_jobs'],
                 every_query_reports_all_three=result['every_query_reports_all_three'], reused=sorted(REUSED))
    write_json(logs / 'entry-norm-audit.json', audit)
    write_json(logs / 'entry-norm-source-scan.json', dict(base, anonymous_regressions=3, **result))
    print(json.dumps({k: audit[k] for k in ('lake_jobs', 'public_producers', 'anonymous_regressions',
                                           'query_count', 'every_query_reports_all_three', 'passed')}))


if __name__ == '__main__':
    main()
