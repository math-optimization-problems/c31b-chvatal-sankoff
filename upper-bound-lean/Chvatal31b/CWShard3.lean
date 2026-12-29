module

public import Chvatal31b.AutomatonCore
public import Chvatal31b.StateTables
public import Chvatal31b.EdgeTables


@[expose] public section

namespace Chvatal31b

private theorem cw_s3_c0 : checkRangeCW stateCode stateV edgePack 1740 58 = true := by decide +kernel
private theorem cw_s3_c1 : checkRangeCW stateCode stateV edgePack 1798 58 = true := by decide +kernel
private theorem cw_s3_c2 : checkRangeCW stateCode stateV edgePack 1856 58 = true := by decide +kernel
private theorem cw_s3_c3 : checkRangeCW stateCode stateV edgePack 1914 58 = true := by decide +kernel
private theorem cw_s3_c4 : checkRangeCW stateCode stateV edgePack 1972 58 = true := by decide +kernel
private theorem cw_s3_c5 : checkRangeCW stateCode stateV edgePack 2030 58 = true := by decide +kernel
private theorem cw_s3_c6 : checkRangeCW stateCode stateV edgePack 2088 58 = true := by decide +kernel
private theorem cw_s3_c7 : checkRangeCW stateCode stateV edgePack 2146 58 = true := by decide +kernel
private theorem cw_s3_c8 : checkRangeCW stateCode stateV edgePack 2204 58 = true := by decide +kernel
private theorem cw_s3_c9 : checkRangeCW stateCode stateV edgePack 2262 58 = true := by decide +kernel

theorem cw_shard_3 (u : Nat) (hlo : 1740 ≤ u) (hhi : u < 2320) :
    checkStateCW stateCode stateV edgePack u = true := by
  by_cases h0 : u < 1798
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1740 cw_s3_c0 u (by omega) h0
  by_cases h1 : u < 1856
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1798 cw_s3_c1 u (by omega) h1
  by_cases h2 : u < 1914
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1856 cw_s3_c2 u (by omega) h2
  by_cases h3 : u < 1972
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1914 cw_s3_c3 u (by omega) h3
  by_cases h4 : u < 2030
  · exact checkRangeCW_sound stateCode stateV edgePack 58 1972 cw_s3_c4 u (by omega) h4
  by_cases h5 : u < 2088
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2030 cw_s3_c5 u (by omega) h5
  by_cases h6 : u < 2146
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2088 cw_s3_c6 u (by omega) h6
  by_cases h7 : u < 2204
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2146 cw_s3_c7 u (by omega) h7
  by_cases h8 : u < 2262
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2204 cw_s3_c8 u (by omega) h8
  exact checkRangeCW_sound stateCode stateV edgePack 58 2262 cw_s3_c9 u (by omega) hhi

end Chvatal31b
