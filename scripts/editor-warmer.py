"""Prepare Colab editor artifacts. Never a verification result."""
from pathlib import Path
import json,os,sys,shutil,subprocess
import neon_bundle as nb
import neon_restore as nr
stage=os.environ['GROUP']
mods={"spectral":["CriticalEmbedding.Coefficients.NativeFixedValueDirectionEval","CriticalEmbedding.Coefficients.NativeGroupReserveReadings","CriticalEmbedding.Coefficients.NativeMovingRowsFiber","CriticalEmbedding.Coefficients.NativeMovingSchurFiber","CriticalEmbedding.Coefficients.NativeOrdinaryCommonTables","CriticalEmbedding.Coefficients.NativeOrdinaryElectedParts","CriticalEmbedding.Coefficients.NativeOrdinaryElectedSnd","CriticalEmbedding.Coefficients.NativeOrdinaryFormGroup","CriticalEmbedding.Coefficients.NativeOrdinaryProgramReserve","CriticalEmbedding.Coefficients.NativeOrdinaryReadCoordinates","CriticalEmbedding.Coefficients.NativeOrdinaryReserveCombinators","CriticalEmbedding.Coefficients.NativeOrdinaryReserveReadings","CriticalEmbedding.Coefficients.NativeOrdinaryReserveUpgrade","CriticalEmbedding.Coefficients.NativeOrdinaryScalarEntries","CriticalEmbedding.Coefficients.NativeOrdinarySchurNormal","CriticalEmbedding.Coefficients.NativeOrdinarySchurTransport","CriticalEmbedding.Coefficients.NativeOrdinarySpectrumInside","CriticalEmbedding.Coefficients.NativeOrdinarySpectrumWindow","CriticalEmbedding.Coefficients.NativeOrdinaryTensorTransport","CriticalEmbedding.Coefficients.NativeOriginalMovingOrdinary","CriticalEmbedding.Coefficients.NativeOriginalMovingRows","CriticalEmbedding.Coefficients.NativeOriginalQuadraticSpectrum"],"band":["CriticalEmbedding.Feedback.Neon2MainBandUniformPrices","CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets","CriticalEmbedding.Feedback.Neon2MainRoomHistoryJets","CriticalEmbedding.Feedback.Neon2MainRoomHomotopy","CriticalEmbedding.Feedback.Neon2MainRoomSheetPack","CriticalEmbedding.Feedback.Neon2MainRoomWhitenedCutJets","CriticalEmbedding.Feedback.Neon2MainSingleBandSolver"],"history":["CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder","CriticalEmbedding.Coefficients.NativeChargedPrimaryReceivers","CriticalEmbedding.Coefficients.NativeElectionRadialCharges","CriticalEmbedding.Coefficients.NativeElectionScalarEntries","CriticalEmbedding.Coefficients.NativePhysicalHermiteOperators","CriticalEmbedding.Coefficients.NativePureOrdinaryRows","CriticalEmbedding.Coefficients.NativePureOrdinarySchwartzPrice"]}[stage]
sha='cb9049407fe1b22ce679d62f89f82621f4024f2a'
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