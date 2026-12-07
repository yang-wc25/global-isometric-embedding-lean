# Q2 fixed-source recovery handoff

This is a new cloud readback performed while the workspace host is offline. Repository: yang-wc25/global-isometric-embedding-lean. All 23 project source bodies were fetched from commit 027b19be8b36afdcbde5a73579d4473a52e154d5. For the 22 dependencies use the canonical paths formed from the module names below. For Q2 itself use CriticalEmbedding/ThirdBatch07/verification/q2-r6-producer-native-01/completion/q2-attempt02/producer.lean.txt. Together these sources are 231353 UTF-8 bytes. Each returned Git blob, locally computed Git blob, byte count and SHA-256 matched the corresponding entry of the archived producer receipt (23/23). These are source checks. The current host's object files cannot be inspected during this outage.

## Project source DAG

Each module name has prefix CriticalEmbedding. Direct project imports use the row numbers in the same table. The last two fields are the complete Git blob and SHA-256. A dash means zero direct project imports. The 21 project modules reachable from Installation.NativeAccelerationJets include Installation.NormalStrain. Q2 adds ThirdBatch07.TerminalMixedGram (its only project import is Installation.NormalStrain) and ThirdBatch07.StrongDonorGram. External package imports are outside this table.

```text
id | module | direct | bytes | git | sha256
01 | Convergence.Smoothing.PhysicalTransport | 04 | 13609 | e784dd76d9b284b88d04e6dd0e8ee4c339d9540e | 6b323daf00604ea84ca606319a6c9af5588ef6eacf8726b7a48bf0fb2570cbcb
02 | Convergence.Smoothing.TensorJetEvaluation | - | 4591 | 94b401601107dfb182d90dab4d37c1236b3ee608 | d117e0df2154423777c440b68f3f21ce1d982bb8ce96d6a8081b348c214993d9
03 | Foundations.Target | - | 1675 | ed0881b479ad7be23df395174b1b3fe962363e71 | 1790d60c10ae72d97276c01fcc7a0d9768ab989485b2b6862de667efa40119a8
04 | Installation.Bridges | 03 | 2012 | b167aff72aa62aafe6e96b0430229a7e6eaa5da5 | b92546b2511b6326b05ca92389babab81159132e9f7dadb0bbcc1005b96c9d2b
05 | Installation.DonorGramJets | 06 | 13044 | 97dee1bec7480f333c73b917f69c924e166e820c | 7d6f0b39d301bcac1fb4b2e51f40f2d48cd967138d21db46eeeb8b5077c42feb
06 | Installation.DonorJets | 04,19 | 13795 | 29e668e52f224b8ad4033e212ef099b828656be4 | 433d8c7d57a35115aaa3032d5bd45361ff1f3140888306ab6b5fbbc6f703be44
07 | Installation.NativeAccelerationJets | 18 | 9101 | ee71b7160c7c263dea1551c6d3897382b15b3701 | 839f9f084ebb2e488d3b82cc5ea5516b3410b2949ede1096a736d36b804b744d
08 | Installation.NativeCircleAcceleration | 17,20 | 10181 | 41869d679da87dfe183982f17dfcdff414c671da | f947e264e9b6ce51ff86e61a766fef47c9ecde00822eb7b17b8440e8a6484a36
09 | Installation.NativeCircleAccelerationCost | 08 | 5543 | 8a4ba57cd9b41e8d2efd0a6e53901122bbe854af | d6b1112104e90a394e7510d439987d18d1f779fabe9a35f035e7cea1a03f8711
10 | Installation.NativeCircleJets | 12 | 17129 | a5f6a0d3ab6f72431a6dad76c1d236e79f57a836 | 7a6ea750e65163aae1b2a8cf3e85fed7b1e9dc327b24d0251331815991f17f65
11 | Installation.NativeCircleLeakage | 01,08 | 4072 | d5b5d89c014033119ac67f8ad1321e4276f11e4f | 9b4233e0a7a15eeee07fd658b10543bf17be9cda1c4f2289d351028a350b489d
12 | Installation.NativeCircleRowJets | 14 | 7631 | bc861bcc98984581db94a247cec1ea49aa149402 | a8d1dd401a4a775932f8c1340a3906bcf371ee049d50ced28b38b1e6ffb1e4d2
13 | Installation.NativeCircleShapeStep | 09,11 | 13858 | 92683201e83458e096dbd1f784c6096a1f3b2172 | 504b58d78e1c8c85c3b3bb714737284289fa120945cce46ec2204a82b93618ad
14 | Installation.NativeCircleStage | 05,16,21 | 16392 | b0ef5197cb7910858e6496ec9b3528f13ef20ed7 | 678d1414cd98bbdcd28e18646f308732a19eacaa7abf6c160588bec1735ca8d2
15 | Installation.NativeCircleTensor | 02,10 | 7828 | 03ca5344b957f4e5020dc15469576db74f39078f | 4268ab41e3e3f63bcb3181724d1b579fed1a0318d909a38082dec1342db4e3e1
16 | Installation.NativePhaseJets | 04 | 12638 | f9d7c0c2965e8ea583ce806c849d056e0f6725d0 | 0a4ed6799dbb8ca6931accf1dbc0c77943bc0b8e5b9c7593b22d28eb2b6b496c
17 | Installation.NativePhysicalCircleJets | 15 | 7405 | 82ba7fbd6b9f6fbac8192f5f896f69d8c359354c | 618777ac9d756d311234951615147ca1d0c82101e8b5536ae8f201de3deb4b90
18 | Installation.NativePhysicalCircleShape | 13 | 6941 | 511b8e7175b39f3002195d8512b25294618d6453 | ea9ad512539e40cdc3c86adb21a3dd80b994fdcba2f1d461630c8740c464d268
19 | Installation.NormalStrain | - | 13779 | 2eb28d55251017c8916909a13f93a99f0f0e5f41 | fd2ff9f6e930f3ff4dd2994650fd7e9d866686288c49c7d1beb322953901f1a6
20 | Installation.PolarGap | - | 6728 | 41f2790b0ca29b911a327ff2cbd2c7383fa0ce4c | 298c965e8c76b3922cb3a0512567c29919872d525a35d663594187fc214a2d87
21 | Reference.PrimitiveMetricIdentity | 03 | 31432 | 38ab39f6c58e7a02de7342bac4ec3dc55bff11a5 | 280fb51dba4e4e0007f8d27ec4f7df068ee96ac8189036abc3eef80f2c639065
22 | ThirdBatch07.StrongDonorGram | 07,23 | 5359 | 284c2afdef30604e1b60a8dde0d9fda19c5e5bd5 | 3096c298097d047a43a12ebf2dd3fcb2a4e12f183fa113dc18d894a39abfbc8b
23 | ThirdBatch07.TerminalMixedGram | 19 | 6610 | d3762b8d79462ba078f445da2bad18f0a33307f3 | 1cac0364e7520137aa190c02064e59b87b5b0cea9b25540580ebde0355322c98
```

## Existing producer and outstanding reader

At the same 027b19be commit the adjacent receipt.json is 7161B, Git b08d877385b48c379be0c7eacf5f255a092a6520, SHA-256 fe8bf04e9c6729db8c0731468f343a6082271ea8c8d3eef87fcad9eb6b6b2648. It records two commands: Lake build of +CriticalEmbedding.ThirdBatch07.StrongDonorGram, then lake env lean -j1 -DwarningAsError=true on the producer source. The observed exit codes are [0,0]. The producer is 5359B; the receipt and both source archives agree on its bytes.

At commit 45dbfae573a194353791b0b3eb0d51562c5ab8de, CriticalEmbedding/ThirdBatch07/verification/pending-candidates-01/sources/StrongDonorIndependentChecks.lean.source.txt is 1930B, Git 30b88cc22f4cb2de9d9faeee099a78d55d2ce0b3, SHA-256 dd86148dfc241f90f7bb22a5ca0daa888b0d1764baef1b0dbdcb2f5694135356. Its only import is the Q2 producer. Lines 18-19 query the actual public declaration and its axioms. Lines 21-37 typecheck a complete independent example with all 22 explicit arguments in declaration order: J O S hO hSO L b Vd B Q μ C t hμ hC ht ht₁ hb hV bV hQ dV. The exact conclusion is a nativeScale J-jet budget of the normalized Riesz Gram operator for (μ/(2*C)) times packetPosition L b Vd, including both leading and slow-column prices. The reader has no observed strict run or kernel output in this handoff. The axioms query concerns the named public producer; an anonymous example has no retained global name.

## One-module query, exact bytes

At the same 45dbfae5 commit the source is CriticalEmbedding/ThirdBatch07/verification/master-carrier-and-price-reuse-01/validation/PendingPublicQueries.lean.source.txt, 3676B, Git 139dafb80733158b4533a19be7d5a451d26d208d. Use source line 2, blank line 10 and lines 18-23, including the final newline. The following code block content is 381B, Git beae6628daa6ddb5a60c3a63f89d30ec5a0a5d44, SHA-256 00853d105b2765d75bb8de0bfb7ddbba4b2222cba05f3a751769b480f14006c5.

```lean
import CriticalEmbedding.ThirdBatch07.StrongDonorGram

set_option pp.all true in
set_option pp.maxSteps 1000000 in
#check @CriticalEmbedding.ThirdBatch07.StrongDonorGram.strong_gramOperator_divided_slow_column_jets
set_option pp.all false in
set_option pp.universes false in
#print axioms CriticalEmbedding.ThirdBatch07.StrongDonorGram.strong_gramOperator_divided_slow_column_jets
```

Run the strict reader and exact query on the materialized Q2 olean before claiming a full type or an axiom list. At fixed 45dbfae5 the two canonical Q2 producer/reader paths returned 404. The archived texts above are data evidence. No Lean, Lake, source modification or publication was performed for this readback.

## Earlier host-only files

Only the previously measured identities of the following files are available here. Their original bytes and post-outage existence remain unverified.

- c07-pending-nonpulse-gate-choice-01.md: 6605B, Git 32a28854e3f2581222b99adcb612e1ef72ea181b.
- c07-pending-nonpulse-cache-audit-01.json: 48001B, Git f1c5c50f3022db5314bbbcf81765443302d43635.
- c07-pending-nonpulse-cache-audit-01.py: 5417B, Git 567c824f80f896cadc4ee9ee0d5b3b8a1207dc33.
