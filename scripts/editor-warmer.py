"""Prepare Colab editor artifacts. Never a verification result."""
from pathlib import Path
import json,os,sys,shutil,subprocess
import neon_bundle as nb
import neon_restore as nr
stage=os.environ['GROUP']
mods=["CriticalEmbedding.Feedback.HistoryCenterEntry","CriticalEmbedding.Feedback.HistoryCompleteSplit","CriticalEmbedding.Feedback.HistoryFineReturnBudget","CriticalEmbedding.Feedback.HistoryFineReturnGate","CriticalEmbedding.Feedback.HistoryFineReturnGrowth","CriticalEmbedding.Feedback.HistoryFineReturnLedger","CriticalEmbedding.Feedback.HistoryFineReturnTables","CriticalEmbedding.Feedback.HistoryFineSplit","CriticalEmbedding.Feedback.HistoryFineTables","CriticalEmbedding.Feedback.HistoryFineWords","CriticalEmbedding.Feedback.HistoryMixedMesh","CriticalEmbedding.Feedback.HistoryParameterReserve","CriticalEmbedding.Feedback.HistoryPureSplit","CriticalEmbedding.Feedback.Neon2KeySupportGeometry","CriticalEmbedding.Feedback.Neon2LeftRightPhases","CriticalEmbedding.Feedback.Neon2MainPaletteAdapter","CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap","CriticalEmbedding.Feedback.Neon2MainStageGlue","CriticalEmbedding.Feedback.Neon2PhaseAndCarrierGlue","CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge","CriticalEmbedding.Feedback.Neon2PrimaryMarginAndSplitGlue","CriticalEmbedding.Feedback.Neon2SplitFourthTensorBridge","CriticalEmbedding.Feedback.Neon2StageAParameters","CriticalEmbedding.Feedback.Neon2StageSupportBridge","CriticalEmbedding.Feedback.Neon2TwoBandMarginPaletteBridge","CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly","CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse","CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget","CriticalEmbedding.Feedback.RecordedPacketContinuation","CriticalEmbedding.Feedback.SpatialBookPrefix","CriticalEmbedding.Feedback.SpatialBookPurchase","CriticalEmbedding.Feedback.SpatialProjectedMask","CriticalEmbedding.Feedback.SpatialRoomPrincipal","CriticalEmbedding.Feedback.SpatialSamplingPurchase","CriticalEmbedding.Feedback.SpatialSamplingTariff"]
sha='b393b245cdb19c62867be490029a62f0a31928e5'
keys={}
for m in mods:
    spec={"commit_sha":sha,"req":{"targets":[m],"files":[],"overlays":[],"allow_top":False}}
    k=nb.plan(spec)
    if not k.get(m): raise ValueError(m)
    keys.update(k)
if sys.argv[1]=="restore":
    nr.restore(keys,"editor")
    print("sources",len(keys),len(mods))
elif sys.argv[1]=="build":
    # Only already-covered upstream dependencies, no new proof targets.
    result = subprocess.run(["lake","build",*mods], stdout=open('/tmp/prepare.log','w'),stderr=subprocess.STDOUT)
    print("return",result.returncode)
    for line in Path('/tmp/prepare.log').read_text(errors='replace').splitlines():
        if line.startswith(('error:', '✔','✖','Build completed')): print(line[:200])
    result.check_returncode()
elif sys.argv[1]=="export":
    src=nb.ROOT/"lib/lean"
    d=Path('editor-extra');d.mkdir(exist_ok=True)
    manifest={}
    for m in mods:
        stem=m.replace(".","/")+"."
        files={}
        for ext in ['olean','olean.server','olean.private','ilean','ir']:
            f=stem+ext
            if (src/f).is_file():
                (d/f).parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(src/f,d/f)
                files[f]=(d/f).stat().st_size
        assert stem+'olean' in files
        manifest[m]=[keys[m],files]
    (d/'manifest.json').write_text(json.dumps(manifest))
    print("packed",len(manifest))