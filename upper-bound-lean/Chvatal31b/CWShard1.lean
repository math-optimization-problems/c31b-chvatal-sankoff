module

public import Chvatal31b.AutomatonCore
public import Chvatal31b.StateTables
public import Chvatal31b.EdgeTables


@[expose] public section

namespace Chvatal31b

private theorem cw_s1_c0 : checkRangeCW stateCode stateV edgePack 580 58 = true := by decide +kernel
private theorem cw_s1_c1 : checkRangeCW stateCode stateV edgePack 638 58 = true := by decide +kernel
private theorem cw_s1_c2 : checkRangeCW stateCode stateV edgePack 696 58 = true := by decide +kernel
private theorem cw_s1_c3 : checkRangeCW stateCode stateV edgePack 754 58 = true := by decide +kernel
private theorem cw_s1_c4 : checkRangeCW stateCode stateV edgePack 812 58 = true := by decide +kernel
private theorem cw_s1_c5 : checkRangeCW stateCode stateV edgePack 870 58 = true := by decide +kernel
private theorem cw_s1_c6 : checkRangeCW stateCode stateV edgePack 928 58 = true := by decide +kernel
private theorem cw_s1_c7 : checkRangeCW stateCode stateV edgePack 986 58 = true := by decide +kernel
private theorem cw_s1_c8 : checkRangeCW stateCode stateV edgePack 1044 58 = true := by decide +kernel
private theorem cw_s1_c9 : checkRangeCW stateCode stateV edgePack 1102 58 = true := by decide +kernel

theorem cw_shard_1 (u : Nat) (hlo : 580 ≤ u) (hhi : u < 1160) :
    checkStateCW stateCode stateV edgePack u = true := by
  by_cases h0 : u < 638
  · exact checkRangeCW_sound stateCode stateV edgePack 58 580 cw_s1_c0 u (by omega) h0
  by_cases h1 : u < 696
  · exact checkRangeCW_sound stateCode stateV edgePack 58 638 cw_s1_c1 u (by omega) h1
  by_cases h2 : u < 754
  · exact checkRangeCW_sound stateCode stateV edgePack 58 696 cw_s1_c2 u (by omega) h2
  by_cases h3 : u < 812
  · exact checkRangeCW_sound stateCode stateV edgePack 58 754 cw_s1_c3 u (by omega) h3
  by_cases h4 : u < 870
  · exact checkRangeCW_sound stateCode stateV edgePack 58 812 cw_s1_c4 u (by omega) h4
  by_cases h5 : u < 928
  · exact checkRangeCW_sound stateCode stateV edgePack 58 870 cw_s1_c5 u (by omega) h5
  by_cases h6 : u < 986
  · exact checkRangeCW_sound stateCode stateV edgePack 58 928 cw_s1_c6 u (by omega) h6
  by_cases h7 : u < 1044
  · exact checkRangeCW_sound stateCode stateV edgePack 58 986 cw_s1_c7 u (by omega) h7
  by_cases h8 : u < 1102
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1044 cw_s1_c8 u (by omega) h8
  exact checkRangeCW_sound stateCode stateV edgePack 58 1102 cw_s1_c9 u (by omega) hhi

end Chvatal31b
