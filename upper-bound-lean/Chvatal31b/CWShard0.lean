module

public import Chvatal31b.AutomatonCore
public import Chvatal31b.StateTables
public import Chvatal31b.EdgeTables


@[expose] public section

namespace Chvatal31b

private theorem cw_s0_c0 : checkRangeCW stateCode stateV edgePack 0 58 = true := by decide +kernel
private theorem cw_s0_c1 : checkRangeCW stateCode stateV edgePack 58 58 = true := by decide +kernel
private theorem cw_s0_c2 : checkRangeCW stateCode stateV edgePack 116 58 = true := by decide +kernel
private theorem cw_s0_c3 : checkRangeCW stateCode stateV edgePack 174 58 = true := by decide +kernel
private theorem cw_s0_c4 : checkRangeCW stateCode stateV edgePack 232 58 = true := by decide +kernel
private theorem cw_s0_c5 : checkRangeCW stateCode stateV edgePack 290 58 = true := by decide +kernel
private theorem cw_s0_c6 : checkRangeCW stateCode stateV edgePack 348 58 = true := by decide +kernel
private theorem cw_s0_c7 : checkRangeCW stateCode stateV edgePack 406 58 = true := by decide +kernel
private theorem cw_s0_c8 : checkRangeCW stateCode stateV edgePack 464 58 = true := by decide +kernel
private theorem cw_s0_c9 : checkRangeCW stateCode stateV edgePack 522 58 = true := by decide +kernel

theorem cw_shard_0 (u : Nat) (hlo : 0 ≤ u) (hhi : u < 580) :
    checkStateCW stateCode stateV edgePack u = true := by
  by_cases h0 : u < 58
  · exact checkRangeCW_sound stateCode stateV edgePack 58 0 cw_s0_c0 u (by omega) h0
  by_cases h1 : u < 116
  · exact checkRangeCW_sound stateCode stateV edgePack 58 58 cw_s0_c1 u (by omega) h1
  by_cases h2 : u < 174
  · exact checkRangeCW_sound stateCode stateV edgePack 58 116 cw_s0_c2 u (by omega) h2
  by_cases h3 : u < 232
  · exact checkRangeCW_sound stateCode stateV edgePack 58 174 cw_s0_c3 u (by omega) h3
  by_cases h4 : u < 290
  · exact checkRangeCW_sound stateCode stateV edgePack 58 232 cw_s0_c4 u (by omega) h4
  by_cases h5 : u < 348
  · exact checkRangeCW_sound stateCode stateV edgePack 58 290 cw_s0_c5 u (by omega) h5
  by_cases h6 : u < 406
  · exact checkRangeCW_sound stateCode stateV edgePack 58 348 cw_s0_c6 u (by omega) h6
  by_cases h7 : u < 464
  · exact checkRangeCW_sound stateCode stateV edgePack 58 406 cw_s0_c7 u (by omega) h7
  by_cases h8 : u < 522
  · exact checkRangeCW_sound stateCode stateV edgePack 58 464 cw_s0_c8 u (by omega) h8
  exact checkRangeCW_sound stateCode stateV edgePack 58 522 cw_s0_c9 u (by omega) hhi

end Chvatal31b
