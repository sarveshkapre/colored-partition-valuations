module

public import OddPartReflect

/-! Residues for the six starting digits and the three-digit block.
All numerical equalities below are reduced by Lean's kernel. -/

@[expose] public section

namespace OddPart
open BaseFour
local notation "T" => (Polynomial.X : P)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def wSmall1 : Rows := ([3],[1])
private def wSmall2 : Rows := ([3,2],[3])
private def wSmall3 : Rows := ([3,2],[3])
private def wSmall4 : Rows := ([3,2],[3])
private def wSmall5 : Rows := ([3,2],[3])
private def wSmall6 : Rows := ([3,2],[3])
private def wSmall7 : Rows := ([3,2],[3])
private def wSmall8 : Rows := ([3,2],[3])
private def wSmall9 : Rows := ([3,2],[3])
private def wSmall10 : Rows := ([3,2],[3])
private theorem powerSmall : Cong 4 ((W-1)^1023) (pack wSmall10) := by
  have h0 : twistPower 4 0 = ([1],[]) := rfl
  have h1 : twistPower 4 1 = wSmall1 := by
    rw [twistPower,h0]; decide +kernel
  have h2 : twistPower 4 2 = wSmall2 := by
    rw [twistPower,h1]; decide +kernel
  have h3 : twistPower 4 3 = wSmall3 := by
    rw [twistPower,h2]; decide +kernel
  have h4 : twistPower 4 4 = wSmall4 := by
    rw [twistPower,h3]; decide +kernel
  have h5 : twistPower 4 5 = wSmall5 := by
    rw [twistPower,h4]; decide +kernel
  have h6 : twistPower 4 6 = wSmall6 := by
    rw [twistPower,h5]; decide +kernel
  have h7 : twistPower 4 7 = wSmall7 := by
    rw [twistPower,h6]; decide +kernel
  have h8 : twistPower 4 8 = wSmall8 := by
    rw [twistPower,h7]; decide +kernel
  have h9 : twistPower 4 9 = wSmall9 := by
    rw [twistPower,h8]; decide +kernel
  have h10 : twistPower 4 10 = wSmall10 := by
    rw [twistPower,h9]; decide +kernel
  exact h10 ▸ twist_ok 4 10

theorem basis0 : Cong 4 (F (T^0)) (poly [1]) := by
  have h : Cong 4 (T^0) (poly [1]) := ⟨0,by simp [poly]⟩
  have v : blockRow 4 wSmall10 [1] = [1] := by decide +kernel
  exact v ▸ block_ok powerSmall h

theorem basis1 : Cong 4 (F (T^1)) (poly [2]) := by
  have h : Cong 4 (T^1) (poly [0,1]) := ⟨0,by simp [poly]⟩
  have v : blockRow 4 wSmall10 [0,1] = [2] := by decide +kernel
  exact v ▸ block_ok powerSmall h

theorem basis2 : Cong 4 (F (T^2)) (poly []) := by
  have h : Cong 4 (T^2) (poly [0,0,1]) := ⟨0,by simp [poly]; ring⟩
  have v : blockRow 4 wSmall10 [0,0,1] = [] := by decide +kernel
  exact v ▸ block_ok powerSmall h

theorem basis3 : Cong 4 (F (T^3)) (poly []) := by
  have h : Cong 4 (T^3) (poly [0,0,0,1]) := ⟨0,by simp [poly]; ring⟩
  have v : blockRow 4 wSmall10 [0,0,0,1] = [] := by decide +kernel
  exact v ▸ block_ok powerSmall h

private def wSeed1 : Rows := ([16777215],[1])
private def wSeed2 : Rows := ([16777215,6,16777212],[3,16777208,4])
private def wSeed3 : Rows := ([16777215,42,16776936,672,16776496,352,16777152],[7,16777104,504,16776256,880,16776832,64])
private def wSeed4 : Rows := ([16777215,210,16769936,99008,16077088,2956096,8715136,14883840,14453504,451072,5896192,4710400,15446016,221184,16760832],[15,16776096,24752,16522624,1478048,11402496,13023360,11724800,9065216,11792384,12953600,11452416,1437696,16547840,16384])
private def wSeed5 : Rows := ([16777215,930,16633376,8860544,11490624,2515072,3833600,6285312,15458816,814080,9646080,10207232,13524992,2015232,5865472,9961472,12255232,7995392,15728640,4194304,6291456,12582912,8388608],[31,16767296,949344,7294720,5645888,920064,12318976,7565312,7959040,14180352,12324864,3244032,4251648,9764864,3047424,5242880,4915200,6291456,13631488,8388608,14680064,0,8388608])
private def wSeed6 : Rows := ([16777215,3906,14235712,6479616,8435328,5286144,12901888,14848000,15758336,6780928,9330688,13860864,16171008,12156928,13828096,9437184,131072,6029312,6291456,8388608,12582912,8388608],[63,16693888,16262336,10808832,15497344,14603264,10244608,9003008,15111168,13156352,13901824,2818048,1818624,11141120,6094848,14680064,2228224,12582912,2097152,0,12582912])
private def wSeed7 : Rows := ([16777215,16002,7659648,5611008,4955392,14348800,474112,13639680,3647488,10055680,5554176,16187392,8749056,12779520,15073280,10485760,11796480,5767168,12582912,0,8388608],[127,16094464,10418560,1252352,4301056,12363776,2892800,12369920,2615296,2195456,2113536,3538944,1015808,13893632,16384000,12582912,15990784,8388608,4194304,0,8388608])
private def wSeed8 : Rows := ([16777215,64770,5472512,14334976,5241344,15492096,16021504,13385728,15355904,14475264,4816896,3014656,15400960,12976128,13369344,4194304,2621440,3145728,8388608],[255,11250176,570112,13318144,15073792,1396736,3557376,2195456,10145792,196608,6324224,15466496,16711680,11010048,15990784,8388608,11010048,0,8388608])
private def wSeed9 : Rows := ([16777215,260610,5112320,15955968,193536,3328000,61440,4751360,12623872,6406144,1245184,6029312,5636096,9175040,9961472,8388608,5242880,6291456],[511,5854208,12346880,2781184,5702656,10133504,6590464,14876672,6397952,393216,4259840,14155776,8257536,5242880,15204352,0,5242880])
private def wSeed10 : Rows := ([16777215,1045506,3671040,14610432,9562112,13471744,6414336,5308416,3227648,6520832,2490368,12058624,11272192,1572864,3145728,0,10485760,12582912],[1023,12232704,2411520,10805248,14288896,16072704,11083776,4587520,7553024,786432,8519680,11534336,16515072,10485760,13631488,0,10485760])
private theorem powerSeed : Cong 16777216 ((W-1)^1023) (pack wSeed10) := by
  have h0 : twistPower 16777216 0 = ([1],[]) := rfl
  have h1 : twistPower 16777216 1 = wSeed1 := by
    rw [twistPower,h0]; decide +kernel
  have h2 : twistPower 16777216 2 = wSeed2 := by
    rw [twistPower,h1]; decide +kernel
  have h3 : twistPower 16777216 3 = wSeed3 := by
    rw [twistPower,h2]; decide +kernel
  have h4 : twistPower 16777216 4 = wSeed4 := by
    rw [twistPower,h3]; decide +kernel
  have h5 : twistPower 16777216 5 = wSeed5 := by
    rw [twistPower,h4]; decide +kernel
  have h6 : twistPower 16777216 6 = wSeed6 := by
    rw [twistPower,h5]; decide +kernel
  have h7 : twistPower 16777216 7 = wSeed7 := by
    rw [twistPower,h6]; decide +kernel
  have h8 : twistPower 16777216 8 = wSeed8 := by
    rw [twistPower,h7]; decide +kernel
  have h9 : twistPower 16777216 9 = wSeed9 := by
    rw [twistPower,h8]; decide +kernel
  have h10 : twistPower 16777216 10 = wSeed10 := by
    rw [twistPower,h9]; decide +kernel
  exact h10 ▸ twist_ok 16777216 10

/-- Residue of the seed polynomial after removing its factor T. -/
def seedResidue : Row := [6292480,11534336,11534336,14680064,6291456,8388608,8388608]
theorem seed_ok : Cong 16777216 seed (poly seedResidue) := by
  have h0 : Cong 16777216 (1:P) (poly [1]) := ⟨0,by simp [poly]⟩
  have v1 : rawDigit 16777216 wSeed10 false [1] = [16777215,1046529,15903744,244736,3590144,10983424,5709824,16392192,7815168,14073856,3276800,3801088,6029312,1310720,13631488,13631488,10485760,6291456] := by decide +kernel
  have h1 := v1 ▸ raw_ok powerSeed h0 false
  have v2 : rawDigit 16777216 wSeed10 true [16777215,1046529,15903744,244736,3590144,10983424,5709824,16392192,7815168,14073856,3276800,3801088,6029312,1310720,13631488,13631488,10485760,6291456] = [0,15729664,1887232,10831872,8349696,12427264,4218880,212992,12402688,4849664,4063232,12320768,786432,1048576,7340032,10485760,10485760] := by decide +kernel
  have h2 := v2 ▸ raw_ok powerSeed h1 true
  have v3 : rawDigit 16777216 wSeed10 false [0,15729664,1887232,10831872,8349696,12427264,4218880,212992,12402688,4849664,4063232,12320768,786432,1048576,7340032,10485760,10485760] = [0,629760,8187904,5054464,7274496,3538944,7864320,5242880] := by decide +kernel
  have h3 := v3 ▸ raw_ok powerSeed h2 false
  have v4 : rawDigit 16777216 wSeed10 false [0,629760,8187904,5054464,7274496,3538944,7864320,5242880] = [0,2325504,11419648,8650752,1048576,2097152,8388608,8388608] := by decide +kernel
  have h4 := v4 ▸ raw_ok powerSeed h3 false
  have v5 : rawDigit 16777216 wSeed10 false [0,2325504,11419648,8650752,1048576,2097152,8388608,8388608] = [0,10484736,1572864,13631488,14680064,10485760,8388608,8388608] := by decide +kernel
  have h5 := v5 ▸ raw_ok powerSeed h4 false
  have last : (twisted 16777216 wSeed10 [0,10484736,1572864,13631488,14680064,10485760,8388608,8388608]).2 = seedResidue := by decide +kernel
  exact last ▸ im_ok (twisted_ok powerSeed h5)

/-- Residue after one more normalized block. -/
def nextResidue : Row := [10486784,11534336,11534336,14680064,6291456,8388608,8388608]
theorem next_seed_ok : Cong 16777216 (F seed) (poly nextResidue) := by
  have h0 := seed_ok
  have v1 : unitDigit 16777216 wSeed10 false seedResidue = [10486784,9437184,15728640,2097152,6291456,8388608,8388608] := by decide +kernel
  have h1 := v1 ▸ unit_ok powerSeed h0 false
  have v2 : unitDigit 16777216 wSeed10 true [10486784,9437184,15728640,2097152,6291456,8388608,8388608] = [6290432,13631488,5242880,2097152,10485760,8388608,8388608] := by decide +kernel
  have h2 := v2 ▸ unit_ok powerSeed h1 true
  have v3 : unitDigit 16777216 wSeed10 true [6290432,13631488,5242880,2097152,10485760,8388608,8388608] = nextResidue := by decide +kernel
  have h3 := v3 ▸ unit_ok powerSeed h2 true
  exact h3

end OddPart
