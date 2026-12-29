import BoxTree

namespace Six.EqualCore
open Link

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
def hint_ab : Tree :=
 (.leaf (.energy (vals 809270 1362619 1362619 1362619 1362619 1362619)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem checked_ab : Tree.check .ab hint_ab start = true := by
  decide +kernel

end Six.EqualCore
#print axioms Six.EqualCore.checked_ab
