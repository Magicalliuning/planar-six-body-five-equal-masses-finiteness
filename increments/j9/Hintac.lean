import BoxTree

namespace Six.EqualCore
open Link

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
def hint_ac : Tree :=
 (.splitP (tick 125000)
 (.splitR (tick 1820875)
 (.splitR (tick 1369711)
 (.splitP (tick 15625)
 (.phaseC (.leaf .safeAnchor) (.phaseD (.leaf (.comp (witness .ad 324862 1757098 (vals 105750 0 1526922 1526922 0 1016264) (vals 1055741 0 865419 864222 0 655779)))) (.leaf (.comp (witness .rowB 324862 2784187 (vals 105750 0 0 1526922 1526922 1016264) (vals 1055741 0 0 864222 864222 655779))))))
 (.splitP (tick 52734)
 (.splitR (tick 1175181)
 (.splitQ (tick 125000)
 (.splitH (tick 898344)
 (.leaf (.energy (vals 3881838 809270 1036114 1238205 1036114 1001973)))
 (.phaseC (.leaf .safeAnchor) (.leaf (.comp (witness .ad 396182 1971015 (vals 157261 0 1152015 1526922 1152015 1006783) (vals 1101272 0 866899 1091121 866123 795791))))))
 (.splitH (tick 898344)
 (.splitQ (tick 421875)
 (.leaf (.energy (vals 3881838 809270 1113067 1238205 1113067 1006620)))
 (.splitH (tick 661226)
 (.leaf (.energy (vals 3512028 809270 1184342 1184342 1184342 1011493)))
 (.splitP (tick 30517)
 (.phaseC (.leaf .safeAnchor) (.phaseD (.leaf (.comp (witness .ad 365856 2042878 (vals 132785 4591045 1526922 1526922 4591045 1018707) (vals 1083983 2112960 991933 988600 2109628 740863)))) (.leaf (.comp (witness .rowB 365856 3061185 (vals 132785 4591045 4591045 1526922 1526922 1018707) (vals 1083983 2112960 2112960 988600 988600 740863))))))
 (.leaf (.energy (vals 3122267 809270 1238205 1238205 1238205 1015551))))))
 (.splitP (tick 30517)
 (.phaseC (.leaf .safeAnchor) (.phaseD (.leaf (.comp (witness .ad 330329 1880446 (vals 107337 0 1526922 1526922 0 1032393) (vals 1066824 0 913402 909656 0 674182)))) (.leaf (.comp (witness .rowB 330329 2886138 (vals 107337 0 0 1526922 1526922 1032393) (vals 1066824 0 0 909656 909656 674182))))))
 (.splitH (tick 1186290)
 (.leaf (.energy (vals 3416334 809270 1297887 1297887 1297887 1020435)))
 (.splitQ (tick 421875)
 (.phaseC (.leaf .safeAnchor) (.leaf (.mix (witness .ad 362886 2208074 (vals 129352 3065778 1996323 1526922 1996323 1023358) (vals 1086296 1583512 1139883 1019065 1136636 737196)) (tick 1180586) (tick 1180586) (tick 1011222) (tick 243064))))
 (.splitQ (tick 669922)
 (.phaseC (.leaf .safeAnchor) (.phaseD (.leaf (.mix (witness .ad 364352 2095341 (vals 129352 3065778 1526922 1526922 0 1037742) (vals 1090685 1589910 999117 1022198 0 747077)) (tick 1265147) (tick 1265147) (tick 1017704) (tick 330837))) (.leaf (.mix (witness .ac 364352 2727508 (vals 129352 3065778 0 1526922 1526922 1037742) (vals 1090685 1589910 0 1022198 993763 747077)) (tick 1265147) (tick 1265147) (tick 1017704) (tick 330837)))))
 (.splitH (tick 1350866)
 (.splitP (tick 40618)
 (.phaseC (.leaf .safeAnchor) (.phaseD (.leaf (.mix (witness .ad 333288 1956460 (vals 107923 3065778 1526922 1526922 0 1038341) (vals 1073932 1454357 941475 935515 0 684236)) (tick 1329669) (tick 1329669) (tick 1017968) (tick 379997))) (.leaf (.comp (witness .ac 333288 2491056 (vals 107923 3065778 0 1526922 1526922 1038341) (vals 1073932 1454357 0 935515 935515 684236))))))
 (.leaf (.energy (vals 3247782 809270 1329669 1329669 1329669 1023205))))
 (.phaseC (.leaf .safeAnchor) (.phaseD (.leaf (.mix (witness .ad 350761 2106356 (vals 118174 2010202 1526922 1526922 0 1057688) (vals 1088725 1171496 1001980 993297 0 729137)) (tick 1362619) (tick 1362619) (tick 1026204) (tick 432112))) (.leaf (.mix (witness .ac 350761 2285309 (vals 118174 2010202 0 1526922 1526922 1057688) (vals 1088725 1171496 0 993297 993297 729137)) (tick 1362619) (tick 1362619) (tick 1026204) (tick 432112))))))))))))
 (.leaf .empty))
 (.leaf (.energy (vals 3107702 809270 1362619 1362619 1362619 1060072)))))
 (.leaf .empty))
 (.leaf .empty))
 (.leaf (.energy (vals 2365719 809270 1362619 1362619 1362619 1362619))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem checked_ac : Tree.check .ac hint_ac start = true := by
  decide +kernel

end Six.EqualCore
#print axioms Six.EqualCore.checked_ac
