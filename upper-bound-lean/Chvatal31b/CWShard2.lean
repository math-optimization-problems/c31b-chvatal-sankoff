module

public import Chvatal31b.AutomatonCore
public import Chvatal31b.StateTables
public import Chvatal31b.EdgeTables


@[expose] public section

namespace Chvatal31b

private theorem cw_s2_c0 : checkRangeCW stateCode stateV edgePack 1160 58 = true := by decide +kernel
private theorem cw_s2_c1 : checkRangeCW stateCode stateV edgePack 1218 58 = true := by decide +kernel
private theorem cw_s2_c2 : checkRangeCW stateCode stateV edgePack 1276 58 = true := by decide +kernel
private theorem cw_s2_c3 : checkRangeCW stateCode stateV edgePack 1334 58 = true := by decide +kernel
private theorem cw_s2_c4 : checkRangeCW stateCode stateV edgePack 1392 58 = true := by decide +kernel
private theorem cw_s2_c5 : checkRangeCW stateCode stateV edgePack 1450 58 = true := by decide +kernel
private theorem cw_s2_c6 : checkRangeCW stateCode stateV edgePack 1508 58 = true := by decide +kernel
private theorem cw_s2_c7 : checkRangeCW stateCode stateV edgePack 1566 58 = true := by decide +kernel
private theorem cw_s2_c8 : checkRangeCW stateCode stateV edgePack 1624 58 = true := by decide +kernel
private theorem cw_s2_c9 : checkRangeCW stateCode stateV edgePack 1682 58 = true := by decide +kernel

theorem cw_shard_2 (u : Nat) (hlo : 1160 ≤ u) (hhi : u < 1740) :
    checkStateCW stateCode stateV edgePack u = true := by
  by_cases h0 : u < 1218
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1160 cw_s2_c0 u (by omega) h0
  by_cases h1 : u < 1276
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1218 cw_s2_c1 u (by omega) h1
  by_cases h2 : u < 1334
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1276 cw_s2_c2 u (by omega) h2
  by_cases h3 : u < 1392
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1334 cw_s2_c3 u (by omega) h3
  by_cases h4 : u < 1450
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1392 cw_s2_c4 u (by omega) h4
  by_cases h5 : u < 1508
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1450 cw_s2_c5 u (by omega) h5
  by_cases h6 : u < 1566
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1508 cw_s2_c6 u (by omega) h6
  by_cases h7 : u < 1624
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1566 cw_s2_c7 u (by omega) h7
  by_cases h8 : u < 1682
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1624 cw_s2_c8 u (by omega) h8
  exact checkRangeCW_sound stateCode stateV edgePack 58 1682 cw_s2_c9 u (by omega) hhi

end Chvatal31b
