# Verification of the position, full velocity and complete self-Gram

The PB compiler run at base `72b57b61356d763029a4da446841def3339f924e`
finished 3,805 Lake jobs in 19.20 seconds and then passed five fresh
warnings-as-errors Lean processes. The independent consumer checked all
five explicit producer types and nine axiom reports. Every report
matched the declaration and source line in the Lake output and the name
in the strict output. Each lists exactly `propext`, `Classical.choice`
and `Quot.sound`.
[Successful receipt](../Logs/position-second/receipts.json) ·
[Lake log](../Logs/position-second/lake.log) ·
[Strict consumer log](../Logs/position-second/strict-PositionVelocityChecks.log).

## Successful commands and sources

The dependency build ran
`lake build CriticalEmbedding.NewBatch09.Normal.PositionVelocityChecks CriticalEmbedding`.
Each strict step then compiled its own source with
`-DwarningAsError=true`. All four producer-only strict logs were empty.

| Process | Seconds | Exit code | Raw SHA-256 |
|---|---:|---:|---|
| Lake | 19.20 | 0 | `a7653c3ba78697204d5228de36c5afa8ec125e34bd56800a9dac6a54ab90b466` |
| FramePositionBudget | 3.88 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| VelocitySelfGramBudget | 3.63 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| InImagePositionBudgets | 3.50 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| InImageVelocityBudgets | 6.78 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| PositionVelocityChecks | 2.96 | 0 | `a1e6009f7036166ec1c610f5c66c6a982093c331f17e9bedbccbd726917b448c` |

| Final source | SHA-256 |
|---|---|
| FramePositionBudget | `71c36b6bb128d94c716e6009a89e1f64fe4d858ee2c5030f6eba18894587ec3b` |
| VelocitySelfGramBudget | `eaa8e9234ac057c1b6c528ce34884c56f3c8bdb3e251794322396fb700ed03fb` |
| InImagePositionBudgets | `ad131d24b50d90c3f05ff614658dce2dc472500d1b3510957fe32c10dc5b5504` |
| InImageVelocityBudgets | `48e2420f276614b86855da8adbd3b6551cd5cfb3e0bea29a7a87c7ede39f1c76` |
| PositionVelocityChecks | `93d897f32625d626d5c930ff6be41a5b0f2df1e8cc4cffbd7b2fa6ea15961c21` |

## Failure and independent verification

At base `50c28530118568bcde126f9ff333e96c4bf8db12`, the first Lake
process exited one after 85.78 seconds. Lean inferred the uncomposed
frame field at the last application of the bilinear budget, while the
supplied table concerned the composed frame and strength. The retry
supplied this field and its coefficient argument explicitly. All five
original source snapshots and the actual runner remain archived. Only
the frame-position source changed between the two attempts. The failed
raw log has SHA-256
`769baeb11aae50365b17e4e84cc08032c920f506c1d0db602815164ed09c4f36`.
[Failed receipt](../Logs/position-first/receipts.json) ·
[Original snapshots](../Logs/position-first/source-snapshots.json).

The independent replay verified the six successful exits and raw
digests, both archived runners, all ten source snapshots and the five
current source digests. It checked for placeholders and custom axioms.
The nine reports cover five new theorems and four reused declarations.
In addition, two anonymous examples check the grade-zero velocity
price on a zero-dimensional source and the two ordered mixed terms
in the Gram of two identical unit velocities. Both examples compiled
in the strict consumer and contribute no public names. The final
receipt has SHA-256
`5fc1904f7e0c9bd6284da71783fc5ae249ccc3bf071f936a91b97e78e294081a`.
[Validator](validate_position_velocity.py) · [Audit](../Logs/position-audit.json) ·
[Per-declaration scan](../Logs/position-source-scan.json).

## Mathematical scope

A numerical class for the actual entry operator, full-tensor row and
forcing tables, and actual frame and strength tables must come from the
application. The CB theorem converts those tensor prices into the
actual ordered-entry prices and bounds its coefficient. The resulting coefficient
is used in the literal physical position formed from the strengthened
columns. Two finite bilinear estimates pay for operator composition
and evaluation. A position budget `P` through grade `J+1` gives the
full velocity price `P/δ` and the complete self-Gram price
`2^J (P/δ)²` through grade `J` at every positive width `δ`.

If the closed support of the forcing lies inside the open material
window, all three tables hold on `Set.univ` for both regularity and
observation. The condition pertains to one Euclidean material chart.
Identifying the exact prescribed linear strain also uses normality
and genuine image membership from the separate IL/SP results. The
joint nonlinear correction, chart gluing and global embedding theorem
require further geometric and analytic steps.
[Mathematical audit](../POSITION_VELOCITY_AUDIT.md).
