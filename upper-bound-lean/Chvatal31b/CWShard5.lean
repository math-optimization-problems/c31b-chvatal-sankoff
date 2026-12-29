module

public import Chvatal31b.AutomatonCore
public import Chvatal31b.StateTables
public import Chvatal31b.EdgeTables


@[expose] public section

namespace Chvatal31b

private theorem cw_s5_c0 : checkRangeCW stateCode stateV edgePack 2900 58 = true := by decide +kernel
private theorem cw_s5_c1 : checkRangeCW stateCode stateV edgePack 2958 58 = true := by decide +kernel
private theorem cw_s5_c2 : checkRangeCW stateCode stateV edgePack 3016 58 = true := by decide +kernel
private theorem cw_s5_c3 : checkRangeCW stateCode stateV edgePack 3074 58 = true := by decide +kernel
private theorem cw_s5_c4 : checkRangeCW stateCode stateV edgePack 3132 58 = true := by decide +kernel
private theorem cw_s5_c5 : checkRangeCW stateCode stateV edgePack 3190 58 = true := by decide +kernel
private theorem cw_s5_c6 : checkRangeCW stateCode stateV edgePack 3248 58 = true := by decide +kernel
private theorem cw_s5_c7 : checkRangeCW stateCode stateV edgePack 3306 58 = true := by decide +kernel
private theorem cw_s5_c8 : checkRangeCW stateCode stateV edgePack 3364 58 = true := by decide +kernel
private theorem cw_s5_c9 : checkRangeCW stateCode stateV edgePack 3422 58 = true := by decide +kernel

theorem cw_shard_5 (u : Nat) (hlo : 2900 ≤ u) (hhi : u < 3480) :
    checkStateCW stateCode stateV edgePack u = true := by
  by_cases h0 : u < 2958
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2900 cw_s5_c0 u (by omega) h0
  by_cases h1 : u < 3016
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2958 cw_s5_c1 u (by omega) h1
  by_cases h2 : u < 3074
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3016 cw_s5_c2 u (by omega) h2
  by_cases h3 : u < 3132
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3074 cw_s5_c3 u (by omega) h3
  by_cases h4 : u < 3190
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3132 cw_s5_c4 u (by omega) h4
  by_cases h5 : u < 3248
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3190 cw_s5_c5 u (by omega) h5
  by_cases h6 : u < 3306
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3248 cw_s5_c6 u (by omega) h6
  by_cases h7 : u < 3364
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3306 cw_s5_c7 u (by omega) h7
  by_cases h8 : u < 3422
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3364 cw_s5_c8 u (by omega) h8
  exact checkRangeCW_sound stateCode stateV edgePack 58 3422 cw_s5_c9 u (by omega) hhi

end Chvatal31b
