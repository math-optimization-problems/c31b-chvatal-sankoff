module

public import Chvatal31b.Defs
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Sublists


@[expose] public section

namespace Chvatal31b


theorem lcsLen_nil_left {α : Type*} [DecidableEq α] (ys : List α) : lcsLen [] ys = 0 := by
  simp [lcsLen]

theorem lcsLen_nil_right {α : Type*} [DecidableEq α] (xs : List α) : lcsLen xs [] = 0 := by
  cases xs <;> simp [lcsLen]

theorem lcsLen_cons_same {α : Type*} [DecidableEq α] (a : α) (xs ys : List α) :
    lcsLen (a :: xs) (a :: ys) = lcsLen xs ys + 1 := by
  simp [lcsLen]

theorem lcsLen_cons_ne {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) (xs ys : List α) :
    lcsLen (a :: xs) (b :: ys) = max (lcsLen xs (b :: ys)) (lcsLen (a :: xs) ys) := by
  simp [lcsLen, h]

theorem exists_sublist_lcsLen {α : Type*} [DecidableEq α] :
    ∀ (xs ys : List α), ∃ s : List α, List.Sublist s xs ∧ List.Sublist s ys ∧ s.length = lcsLen xs ys
  | [], ys => ⟨[], List.nil_sublist _, List.nil_sublist _, by simp [lcsLen]⟩
  | _ :: _, [] => ⟨[], List.nil_sublist _, List.nil_sublist _, by simp [lcsLen]⟩
  | a :: xs, b :: ys => by
    by_cases hab : a = b
    · subst hab
      obtain ⟨s, hsx, hsy, hsl⟩ := exists_sublist_lcsLen xs ys
      exact ⟨a :: s, List.Sublist.cons_cons a hsx, List.Sublist.cons_cons a hsy, by simp [lcsLen, hsl]⟩
    · obtain ⟨s1, hs1x, hs1y, hs1l⟩ := exists_sublist_lcsLen xs (b :: ys)
      obtain ⟨s2, hs2x, hs2y, hs2l⟩ := exists_sublist_lcsLen (a :: xs) ys
      by_cases hle : lcsLen xs (b :: ys) ≤ lcsLen (a :: xs) ys
      · refine ⟨s2, hs2x, List.Sublist.cons b hs2y, ?_⟩
        rw [lcsLen_cons_ne hab, max_eq_right hle, hs2l]
      · refine ⟨s1, List.Sublist.cons a hs1x, hs1y, ?_⟩
        rw [lcsLen_cons_ne hab, max_eq_left (le_of_not_ge hle), hs1l]

theorem sublist_length_le_lcsLen {α : Type*} [DecidableEq α] :
    ∀ {xs ys s : List α}, List.Sublist s xs → List.Sublist s ys → s.length ≤ lcsLen xs ys
  | [], _, _, hsx, _ => by
    cases hsx; simp [lcsLen]
  | _ :: _, [], _, _, hsy => by
    cases hsy; simp [lcsLen]
  | a :: xs, b :: ys, s, hsx, hsy => by
    by_cases hab : a = b
    · subst hab
      rw [lcsLen_cons_same]
      cases hsx with
      | cons _ hx =>
        cases hsy with
        | cons _ hy => exact Nat.le_succ_of_le (sublist_length_le_lcsLen hx hy)
        | cons_cons _ hy =>
          have := sublist_length_le_lcsLen (List.sublist_of_cons_sublist hx) hy
          simp; omega
      | cons_cons _ hx =>
        cases hsy with
        | cons _ hy =>
          have := sublist_length_le_lcsLen hx (List.sublist_of_cons_sublist hy)
          simp; omega
        | cons_cons _ hy =>
          have := sublist_length_le_lcsLen hx hy
          simp; omega
    · rw [lcsLen_cons_ne hab]
      cases hsx with
      | cons _ hx => exact le_trans (sublist_length_le_lcsLen hx hsy) (le_max_left _ _)
      | cons_cons _ hx =>
        cases hsy with
        | cons _ hy => exact le_trans (sublist_length_le_lcsLen (List.Sublist.cons_cons a hx) hy) (le_max_right _ _)
        | cons_cons _ _ => exact absurd rfl hab

theorem lcsLen_eq_of_iff_sublist {α : Type*} [DecidableEq α] {xs1 ys1 xs2 ys2 : List α}
    (h1 : ∀ s, List.Sublist s xs1 → List.Sublist s ys1 → ∃ t, List.Sublist t xs2 ∧ List.Sublist t ys2 ∧ t.length = s.length)
    (h2 : ∀ s, List.Sublist s xs2 → List.Sublist s ys2 → ∃ t, List.Sublist t xs1 ∧ List.Sublist t ys1 ∧ t.length = s.length) :
    lcsLen xs1 ys1 = lcsLen xs2 ys2 := by
  apply le_antisymm
  · obtain ⟨s, hx, hy, hl⟩ := exists_sublist_lcsLen xs1 ys1
    obtain ⟨t, htx, hty, htl⟩ := h1 s hx hy
    rw [← hl, ← htl]; exact sublist_length_le_lcsLen htx hty
  · obtain ⟨s, hx, hy, hl⟩ := exists_sublist_lcsLen xs2 ys2
    obtain ⟨t, htx, hty, htl⟩ := h2 s hx hy
    rw [← hl, ← htl]; exact sublist_length_le_lcsLen htx hty

theorem lcsLen_mono {α : Type*} [DecidableEq α] {xs1 xs2 ys1 ys2 : List α}
    (hx : List.Sublist xs1 xs2) (hy : List.Sublist ys1 ys2) : lcsLen xs1 ys1 ≤ lcsLen xs2 ys2 := by
  obtain ⟨s, hsx, hsy, hsl⟩ := exists_sublist_lcsLen xs1 ys1
  rw [← hsl]
  exact sublist_length_le_lcsLen (hsx.trans hx) (hsy.trans hy)

theorem lcsLen_le_left {α : Type*} [DecidableEq α] (xs ys : List α) : lcsLen xs ys ≤ xs.length := by
  obtain ⟨s, hsx, _, hsl⟩ := exists_sublist_lcsLen xs ys
  rw [← hsl]; exact hsx.length_le

theorem lcsLen_le_right {α : Type*} [DecidableEq α] (xs ys : List α) : lcsLen xs ys ≤ ys.length := by
  obtain ⟨s, _, hsy, hsl⟩ := exists_sublist_lcsLen xs ys
  rw [← hsl]; exact hsy.length_le

theorem lcsLen_reverse {α : Type*} [DecidableEq α] (xs ys : List α) :
    lcsLen xs.reverse ys.reverse = lcsLen xs ys := by
  refine lcsLen_eq_of_iff_sublist ?_ ?_
  · intro s hx hy
    exact ⟨s.reverse, by simpa using hx.reverse, by simpa using hy.reverse, s.length_reverse⟩
  · intro s hx hy
    exact ⟨s.reverse, hx.reverse, hy.reverse, s.length_reverse⟩

theorem lcsLen_append_singleton_same {α : Type*} [DecidableEq α] (xs ys : List α) (a : α) :
    lcsLen (xs ++ [a]) (ys ++ [a]) = lcsLen xs ys + 1 := by
  rw [← lcsLen_reverse (xs ++ [a]) (ys ++ [a]), List.reverse_append, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append, lcsLen_cons_same, lcsLen_reverse]

theorem lcsLen_append_singleton_ne {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) (xs ys : List α) :
    lcsLen (xs ++ [a]) (ys ++ [b]) = max (lcsLen xs (ys ++ [b])) (lcsLen (xs ++ [a]) ys) := by
  rw [← lcsLen_reverse (xs ++ [a]) (ys ++ [b]), List.reverse_append, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append, lcsLen_cons_ne h]
  have h1 : lcsLen xs.reverse (b :: ys.reverse) = lcsLen xs (ys ++ [b]) := by
    rw [← lcsLen_reverse xs (ys ++ [b]), List.reverse_append]; simp
  have h2 : lcsLen (a :: xs.reverse) ys.reverse = lcsLen (xs ++ [a]) ys := by
    rw [← lcsLen_reverse (xs ++ [a]) ys, List.reverse_append]; simp
  rw [h1, h2]

theorem lcsLen_append_singleton_left_le {α : Type*} [DecidableEq α] (xs ys : List α) (a : α) :
    lcsLen (xs ++ [a]) ys ≤ lcsLen xs ys + 1 := by
  obtain ⟨s, hsx, hsy, hsl⟩ := exists_sublist_lcsLen (xs ++ [a]) ys
  rw [← hsl]
  have hrev : List.Sublist s.reverse (a :: xs.reverse) := by
    have := hsx.reverse; rwa [List.reverse_append, List.reverse_singleton, List.singleton_append] at this
  generalize hsrev : s.reverse = sr at hrev
  cases hrev with
  | cons _ h =>
    have h1 : List.Sublist s xs := by
      have := h.reverse
      rw [← hsrev, List.reverse_reverse, List.reverse_reverse] at this
      exact this
    exact Nat.le_succ_of_le (sublist_length_le_lcsLen h1 hsy)
  | cons_cons _ h =>
    rename_i s'
    have hs'_eq : s = s'.reverse ++ [a] := by
      have := congrArg List.reverse hsrev
      simpa using this
    have h1 : List.Sublist s'.reverse xs := by simpa using h.reverse
    have h2 : List.Sublist s'.reverse ys := (List.sublist_append_left s'.reverse [a]).trans (hs'_eq ▸ hsy)
    have hle := sublist_length_le_lcsLen h1 h2
    rw [hs'_eq, List.length_append, List.length_singleton]
    omega

theorem lcsLen_append_singleton_right_le {α : Type*} [DecidableEq α] (xs ys : List α) (b : α) :
    lcsLen xs (ys ++ [b]) ≤ lcsLen xs ys + 1 := by
  have hsym : ∀ u v : List α, lcsLen u v = lcsLen v u := fun u v =>
    lcsLen_eq_of_iff_sublist (fun s hx hy => ⟨s, hy, hx, rfl⟩) (fun s hx hy => ⟨s, hy, hx, rfl⟩)
  rw [hsym, hsym xs ys]
  exact lcsLen_append_singleton_left_le ys xs b

theorem lcsLen_append_ge {α : Type*} [DecidableEq α] (xs1 xs2 ys1 ys2 : List α) :
    lcsLen xs1 ys1 + lcsLen xs2 ys2 ≤ lcsLen (xs1 ++ xs2) (ys1 ++ ys2) := by
  obtain ⟨s1, h1x, h1y, h1l⟩ := exists_sublist_lcsLen xs1 ys1
  obtain ⟨s2, h2x, h2y, h2l⟩ := exists_sublist_lcsLen xs2 ys2
  have h := sublist_length_le_lcsLen (h1x.append h2x) (h1y.append h2y)
  rw [List.length_append, h1l, h2l] at h
  exact h

theorem lcsLen_prefix_four_zeros {α : Type*} [DecidableEq α] (z : α) (xs ys : List α) :
    lcsLen ([z, z, z, z] ++ xs) ([z, z, z, z] ++ ys) = lcsLen xs ys + 4 := by
  simp only [List.cons_append, List.nil_append, lcsLen_cons_same]


theorem expectedLcs4_nonneg (n : ℕ) : 0 ≤ expectedLcs4 n := by
  unfold expectedLcs4
  apply div_nonneg
  · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  · positivity

theorem expectedLcs4_le (n : ℕ) : expectedLcs4 n ≤ (n : ℝ) := by
  unfold expectedLcs4
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → Fin 4) : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ (mul_pos hcard_pos hcard_pos)]
  calc
    ∑ x : Fin n → Fin 4, ∑ y : Fin n → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ)
      ≤ ∑ _x : Fin n → Fin 4, ∑ _y : Fin n → Fin 4, (n : ℝ) := by
        refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
        have h := lcsLen_le_left (List.ofFn x) (List.ofFn y)
        rw [List.length_ofFn] at h
        exact_mod_cast h
    _ = (n : ℝ) * ((Fintype.card (Fin n → Fin 4) : ℝ) * (Fintype.card (Fin n → Fin 4) : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private def splitFinAdd (m n : ℕ) :
    (Fin (m + n) → Fin 4) ≃ (Fin m → Fin 4) × (Fin n → Fin 4) where
  toFun f := (fun i => f (Fin.castAdd n i), fun j => f (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv f := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

private lemma list_ofFn_append {m n : ℕ} (u : Fin m → Fin 4) (v : Fin n → Fin 4) :
    List.ofFn (Fin.append u v) = List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi_mn : i < m + n := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    by_cases hi : i < m
    · simp only [hi, ↓reduceDIte]
      have hcast : (⟨i, hi_mn⟩ : Fin (m + n)) = Fin.castAdd n ⟨i, hi⟩ := rfl
      rw [hcast, Fin.append_left]
    · simp only [hi, ↓reduceDIte]
      have hnat : (⟨i, hi_mn⟩ : Fin (m + n)) = Fin.natAdd m ⟨i - m, by omega⟩ := by
        ext; simp; omega
      rw [hnat, Fin.append_right]

theorem expectedLcs4_superadd (m n : ℕ) :
    expectedLcs4 m + expectedLcs4 n ≤ expectedLcs4 (m + n) := by
  unfold expectedLcs4
  set cm : ℝ := (Fintype.card (Fin m → Fin 4) : ℝ)
  set cn : ℝ := (Fintype.card (Fin n → Fin 4) : ℝ)
  set cmn : ℝ := (Fintype.card (Fin (m + n) → Fin 4) : ℝ)
  have hcm : 0 < cm := Nat.cast_pos.mpr Fintype.card_pos
  have hcn : 0 < cn := Nat.cast_pos.mpr Fintype.card_pos
  have hcmn_eq : cmn = cm * cn := by
    dsimp only [cmn, cm, cn]
    rw [Fintype.card_congr (splitFinAdd m n), Fintype.card_prod, Nat.cast_mul]
  have hsum_ge :
      (∑ x1 : Fin m → Fin 4, ∑ y1 : Fin m → Fin 4, (lcsLen (List.ofFn x1) (List.ofFn y1) : ℝ)) * (cn * cn) +
      (∑ x2 : Fin n → Fin 4, ∑ y2 : Fin n → Fin 4, (lcsLen (List.ofFn x2) (List.ofFn y2) : ℝ)) * (cm * cm) ≤
      ∑ x : Fin (m + n) → Fin 4, ∑ y : Fin (m + n) → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ) := by
    have hreidx :
        ∑ x : Fin (m + n) → Fin 4, ∑ y : Fin (m + n) → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ) =
        ∑ p : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ q : (Fin m → Fin 4) × (Fin n → Fin 4),
          (lcsLen (List.ofFn (Fin.append p.1 p.2)) (List.ofFn (Fin.append q.1 q.2)) : ℝ) := by
      rw [← Fintype.sum_equiv (splitFinAdd m n).symm
        (fun p => ∑ y : Fin (m + n) → Fin 4, (lcsLen (List.ofFn (Fin.append p.1 p.2)) (List.ofFn y) : ℝ))
        (fun x => ∑ y : Fin (m + n) → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ)) (fun _ => rfl)]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      exact (Fintype.sum_equiv (splitFinAdd m n).symm
        (fun q => (lcsLen (List.ofFn (Fin.append p.1 p.2)) (List.ofFn (Fin.append q.1 q.2)) : ℝ))
        (fun y => (lcsLen (List.ofFn (Fin.append p.1 p.2)) (List.ofFn y) : ℝ)) (fun _ => rfl)).symm
    rw [hreidx]
    calc
      (∑ x1 : Fin m → Fin 4, ∑ y1 : Fin m → Fin 4, (lcsLen (List.ofFn x1) (List.ofFn y1) : ℝ)) * (cn * cn) +
      (∑ x2 : Fin n → Fin 4, ∑ y2 : Fin n → Fin 4, (lcsLen (List.ofFn x2) (List.ofFn y2) : ℝ)) * (cm * cm)
        = ∑ p : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ q : (Fin m → Fin 4) × (Fin n → Fin 4),
            ((lcsLen (List.ofFn p.1) (List.ofFn q.1) : ℝ) + (lcsLen (List.ofFn p.2) (List.ofFn q.2) : ℝ)) := by
          simp_rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
          have h1 :
              ∑ x1 : Fin m → Fin 4, ∑ _x2 : Fin n → Fin 4, ∑ y1 : Fin m → Fin 4, ∑ _y2 : Fin n → Fin 4,
                (lcsLen (List.ofFn x1) (List.ofFn y1) : ℝ) =
              (∑ x1 : Fin m → Fin 4, ∑ y1 : Fin m → Fin 4, (lcsLen (List.ofFn x1) (List.ofFn y1) : ℝ)) * (cn * cn) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            dsimp only [cn]; ring
          have h2 :
              ∑ _x1 : Fin m → Fin 4, ∑ x2 : Fin n → Fin 4, ∑ _y1 : Fin m → Fin 4, ∑ y2 : Fin n → Fin 4,
                (lcsLen (List.ofFn x2) (List.ofFn y2) : ℝ) =
              (∑ x2 : Fin n → Fin 4, ∑ y2 : Fin n → Fin 4, (lcsLen (List.ofFn x2) (List.ofFn y2) : ℝ)) * (cm * cm) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            dsimp only [cm]; ring
          rw [h1, h2]
      _ ≤ ∑ p : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ q : (Fin m → Fin 4) × (Fin n → Fin 4),
            (lcsLen (List.ofFn (Fin.append p.1 p.2)) (List.ofFn (Fin.append q.1 q.2)) : ℝ) := by
          refine Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => ?_))
          rw [list_ofFn_append, list_ofFn_append]
          exact_mod_cast lcsLen_append_ge (List.ofFn p.1) (List.ofFn p.2) (List.ofFn q.1) (List.ofFn q.2)
  rw [hcmn_eq]
  have hpos1 : 0 < cm * cm := mul_pos hcm hcm
  have hpos2 : 0 < cn * cn := mul_pos hcn hcn
  have hpos12 : 0 < (cm * cn) * (cm * cn) := mul_pos (mul_pos hcm hcn) (mul_pos hcm hcn)
  rw [div_add_div _ _ (ne_of_gt hpos1) (ne_of_gt hpos2), div_le_div_iff₀ (mul_pos hpos1 hpos2) hpos12]
  have hden_eq : cm * cm * (cn * cn) = (cm * cn) * (cm * cn) := by ring
  rw [hden_eq]
  have hsum_ge' :
      (∑ x : Fin m → Fin 4, ∑ y : Fin m → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ)) * (cn * cn) +
      cm * cm * (∑ x : Fin n → Fin 4, ∑ y : Fin n → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ)) ≤
      ∑ x : Fin (m + n) → Fin 4, ∑ y : Fin (m + n) → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ) := by
    linarith [hsum_ge]
  exact mul_le_mul_of_nonneg_right hsum_ge' (le_of_lt hpos12)

theorem expectedLcs4_tendsto_c31b :
    Filter.Tendsto (fun n : ℕ => expectedLcs4 n / (n : ℝ)) Filter.atTop (nhds c31b) := by
  let u : ℕ → ℝ := fun n => -expectedLcs4 n
  have hsub : Subadditive u := fun m n => by
    dsimp only [u]; linarith [expectedLcs4_superadd m n]
  have hbdd : BddBelow (Set.range (fun n : ℕ => u n / (n : ℝ))) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [u]
    cases n with
    | zero => simp
    | succ k =>
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hle := expectedLcs4_le (k + 1)
      rw [neg_div, neg_le_neg_iff, div_le_one hk]
      exact hle
  have htend_neg : Filter.Tendsto (fun n : ℕ => u n / (n : ℝ)) Filter.atTop (nhds hsub.lim) :=
    hsub.tendsto_lim hbdd
  have htend : Filter.Tendsto (fun n : ℕ => expectedLcs4 n / (n : ℝ)) Filter.atTop (nhds (-hsub.lim)) := by
    have h := htend_neg.neg
    refine h.congr (fun n => ?_)
    dsimp only [u]; ring
  have hc31b_eq : c31b = -hsub.lim := by
    unfold c31b
    apply le_antisymm
    · refine csSup_le ⟨expectedLcs4 1 / ((1 : ℕ) : ℝ), 0, rfl⟩ ?_
      rintro _ ⟨n, rfl⟩
      have h := hsub.lim_le_div hbdd (Nat.succ_ne_zero n)
      dsimp only [u] at h
      rw [Nat.succ_eq_add_one, neg_div] at h
      linarith
    · have hne : (Set.range (fun n : ℕ => expectedLcs4 (n + 1) / ((n + 1 : ℕ) : ℝ))).Nonempty :=
        ⟨_, 0, rfl⟩
      have hbdd_above : BddAbove (Set.range (fun n : ℕ => expectedLcs4 (n + 1) / ((n + 1 : ℕ) : ℝ))) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨n, rfl⟩
        have hk : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        rw [div_le_one hk]; exact expectedLcs4_le (n + 1)
      have htend_shift : Filter.Tendsto (fun n : ℕ => expectedLcs4 (n + 1) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (nhds (-hsub.lim)) :=
        htend.comp (Filter.tendsto_add_atTop_nat 1)
      exact le_of_tendsto htend_shift (Filter.Eventually.of_forall (fun n =>
        le_csSup hbdd_above ⟨n, rfl⟩))
  rwa [hc31b_eq]

end Chvatal31b
