module

public import Chvatal31b.AutomatonCore
public import Chvatal31b.StateTables
public import Chvatal31b.EdgeTables


@[expose] public section

namespace Chvatal31b

private theorem cw_s7_c0 : checkRangeCW stateCode stateV edgePack 4060 58 = true := by decide +kernel
private theorem cw_s7_c1 : checkRangeCW stateCode stateV edgePack 4118 58 = true := by decide +kernel
private theorem cw_s7_c2 : checkRangeCW stateCode stateV edgePack 4176 58 = true := by decide +kernel
private theorem cw_s7_c3 : checkRangeCW stateCode stateV edgePack 4234 58 = true := by decide +kernel
private theorem cw_s7_c4 : checkRangeCW stateCode stateV edgePack 4292 58 = true := by decide +kernel
private theorem cw_s7_c5 : checkRangeCW stateCode stateV edgePack 4350 58 = true := by decide +kernel
private theorem cw_s7_c6 : checkRangeCW stateCode stateV edgePack 4408 58 = true := by decide +kernel
private theorem cw_s7_c7 : checkRangeCW stateCode stateV edgePack 4466 58 = true := by decide +kernel
private theorem cw_s7_c8 : checkRangeCW stateCode stateV edgePack 4524 58 = true := by decide +kernel
private theorem cw_s7_c9 : checkRangeCW stateCode stateV edgePack 4582 58 = true := by decide +kernel

theorem cw_shard_7 (u : Nat) (hlo : 4060 ≤ u) (hhi : u < 4640) :
    checkStateCW stateCode stateV edgePack u = true := by
  by_cases h0 : u < 4118
  · exact checkRangeCW_sound stateCode stateV edgePack 58 4060 cw_s7_c0 u (by omega) h0
  by_cases h1 : u < 4176
  · exact checkRangeCW_sound stateCode stateV edgePack 58 4118 cw_s7_c1 u (by omega) h1
  by_cases h2 : u < 4234
  · exact checkRangeCW_sound stateCode stateV edgePack 58 4176 cw_s7_c2 u (by omega) h2
  by_cases h3 : u < 4292
  · exact checkRangeCW_sound stateCode stateV edgePack 58 4234 cw_s7_c3 u (by omega) h3
  by_cases h4 : u < 4350
  · exact checkRangeCW_sound stateCode stateV edgePack 58 4292 cw_s7_c4 u (by omega) h4
  by_cases h5 : u < 4408
  · exact checkRangeCW_sound stateCode stateV edgePack 58 4350 cw_s7_c5 u (by omega) h5
  by_cases h6 : u < 4466
  · exact checkRangeCW_sound stateCode stateV edgePack 58 4408 cw_s7_c6 u (by omega) h6
  by_cases h7 : u < 4524
  · exact checkRangeCW_sound stateCode stateV edgePack 58 4466 cw_s7_c7 u (by omega) h7
  by_cases h8 : u < 4582
  · exact checkRangeCW_sound stateCode stateV edgePack 58 4524 cw_s7_c8 u (by omega) h8
  exact checkRangeCW_sound stateCode stateV edgePack 58 4582 cw_s7_c9 u (by omega) hhi

end Chvatal31b
