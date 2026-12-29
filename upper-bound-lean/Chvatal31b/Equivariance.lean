module

public import Chvatal31b.AutomatonCore
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring


@[expose] public section

namespace Chvatal31b

private theorem testBit_eq_shr_and (n i : Nat) : n.testBit i = (((n >>> i) &&& 1) == 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  cases h : (n / 2 ^ i) % 2 with
  | zero => rfl
  | succ r =>
    have : r = 0 := by omega
    subst this; rfl

private theorem and_one_eq_zero_or_one (x : Nat) : x &&& 1 = 0 ∨ x &&& 1 = 1 := by
  rw [Nat.and_one_is_mod]; omega

private theorem lt_two_pow_of_lt16 {x k : Nat} (hx : x < 16) (hk : ¬ k < 4) : x < 2 ^ k :=
  lt_of_lt_of_le hx (show (2 : Nat) ^ 4 ≤ 2 ^ k from Nat.pow_le_pow_right (by omega) (by omega))

def permLet (σ : Equiv.Perm (Fin 4)) (ch : Nat) : Nat :=
  if h : ch < 4 then (σ ⟨ch, h⟩).val else 4

def permMask (σ : Equiv.Perm (Fin 4)) (m : Nat) : Nat :=
  (if ((m >>> 0) &&& 1) == 1 then 1 <<< (σ 0).val else 0) |||
  (if ((m >>> 1) &&& 1) == 1 then 1 <<< (σ 1).val else 0) |||
  (if ((m >>> 2) &&& 1) == 1 then 1 <<< (σ 2).val else 0) |||
  (if ((m >>> 3) &&& 1) == 1 then 1 <<< (σ 3).val else 0)

theorem permLet_lt4 (σ : Equiv.Perm (Fin 4)) {ch : Nat} (h : ch < 4) :
    permLet σ ch < 4 := by
  simp only [permLet, h, ↓reduceDIte]; exact (σ ⟨ch, h⟩).isLt

theorem permLet_four (σ : Equiv.Perm (Fin 4)) : permLet σ 4 = 4 := by
  simp [permLet]

theorem permLet_eq_iff (σ : Equiv.Perm (Fin 4)) {a b : Nat} (hb : b < 4) :
    (permLet σ a == permLet σ b) = (a == b) := by
  by_cases ha : a < 4
  · simp only [permLet, ha, hb, ↓reduceDIte]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h
      have hfin : σ ⟨a, ha⟩ = σ ⟨b, hb⟩ := Fin.ext h
      have := σ.injective hfin
      exact congrArg Fin.val this
    · intro h; subst h; rfl
  · simp only [permLet, ha, hb, ↓reduceDIte]
    have h1 : (4 == (σ ⟨b, hb⟩).val) = false := by
      have := (σ ⟨b, hb⟩).isLt
      simp only [beq_eq_false_iff_ne]; omega
    have h2 : (a == b) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    rw [h1, h2]

theorem permLet_symm_apply (σ : Equiv.Perm (Fin 4)) {ch : Nat} (h : ch < 4) :
    permLet σ.symm (permLet σ ch) = ch := by
  simp only [permLet, h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]

theorem permLet_apply_symm (σ : Equiv.Perm (Fin 4)) {ch : Nat} (h : ch < 4) :
    permLet σ (permLet σ.symm ch) = ch := by
  simp only [permLet, h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]

theorem permMask_bit (σ : Equiv.Perm (Fin 4)) (m : Nat) (c : Fin 4) :
    (((permMask σ m) >>> (σ c).val) &&& 1) = ((m >>> c.val) &&& 1) := by
  have hbit : ∀ (x : Fin 4) (b : Nat),
      (((if b = 1 then 1 <<< x.val else 0) >>> (σ c).val) &&& 1) =
        if x = σ c ∧ b = 1 then 1 else 0 := by
    intro x b
    by_cases hb : b = 1
    · subst hb
      by_cases hx : x = σ c
      · subst hx; simp only [↓reduceIte, and_self]
        generalize σ c = y; fin_cases y <;> decide
      · simp only [hx, false_and, ↓reduceIte]
        have hv : x.val ≠ (σ c).val := fun h => hx (Fin.ext h)
        revert hv
        generalize x = x'; generalize σ c = y'
        fin_cases x' <;> fin_cases y' <;> decide
    · simp [hb]
  have hor : ∀ a b k : Nat, (((a ||| b) >>> k) &&& 1) = (((a >>> k) &&& 1) ||| ((b >>> k) &&& 1)) := by
    intro a b k
    rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  unfold permMask
  rw [hor, hor, hor]
  simp only [beq_iff_eq]
  rw [hbit (σ 0), hbit (σ 1), hbit (σ 2), hbit (σ 3)]
  have hinj : ∀ i : Fin 4, (σ i = σ c) ↔ (i = c) := fun i => σ.injective.eq_iff
  simp only [hinj]
  fin_cases c
  · change (if (0 : Fin 4) = 0 ∧ _ then 1 else 0) ||| (if (1 : Fin 4) = 0 ∧ _ then 1 else 0) |||
           (if (2 : Fin 4) = 0 ∧ _ then 1 else 0) ||| (if (3 : Fin 4) = 0 ∧ _ then 1 else 0) = _
    simp only [show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
      true_and, false_and, ↓reduceIte, Nat.or_zero]
    rcases and_one_eq_zero_or_one (m >>> 0) with h | h <;> rw [h] <;> decide
  · change (if (0 : Fin 4) = 1 ∧ _ then 1 else 0) ||| (if (1 : Fin 4) = 1 ∧ _ then 1 else 0) |||
           (if (2 : Fin 4) = 1 ∧ _ then 1 else 0) ||| (if (3 : Fin 4) = 1 ∧ _ then 1 else 0) = _
    simp only [show (0 : Fin 4) ≠ 1 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
      true_and, false_and, ↓reduceIte, Nat.or_zero, Nat.zero_or]
    rcases and_one_eq_zero_or_one (m >>> 1) with h | h <;> rw [h] <;> decide
  · change (if (0 : Fin 4) = 2 ∧ _ then 1 else 0) ||| (if (1 : Fin 4) = 2 ∧ _ then 1 else 0) |||
           (if (2 : Fin 4) = 2 ∧ _ then 1 else 0) ||| (if (3 : Fin 4) = 2 ∧ _ then 1 else 0) = _
    simp only [show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
      show (3 : Fin 4) ≠ 2 by decide,
      true_and, false_and, ↓reduceIte, Nat.or_zero, Nat.zero_or]
    rcases and_one_eq_zero_or_one (m >>> 2) with h | h <;> rw [h] <;> decide
  · change (if (0 : Fin 4) = 3 ∧ _ then 1 else 0) ||| (if (1 : Fin 4) = 3 ∧ _ then 1 else 0) |||
           (if (2 : Fin 4) = 3 ∧ _ then 1 else 0) ||| (if (3 : Fin 4) = 3 ∧ _ then 1 else 0) = _
    simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide,
      true_and, false_and, ↓reduceIte, Nat.or_zero, Nat.zero_or]
    rcases and_one_eq_zero_or_one (m >>> 3) with h | h <;> rw [h] <;> decide

theorem permMask_zero (σ : Equiv.Perm (Fin 4)) : permMask σ 0 = 0 := by
  simp [permMask]

theorem permMask_lt16 (σ : Equiv.Perm (Fin 4)) (m : Nat) : permMask σ m < 16 := by
  have hle : ∀ i : Fin 4, (if ((m >>> i.val) &&& 1) == 1 then 1 <<< (σ i).val else 0) < 16 := by
    intro i
    split_ifs
    · have := (σ i).isLt; generalize (σ i).val = k at *; interval_cases k <;> decide
    · decide
  unfold permMask
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  exact Nat.or_lt_two_pow (n := 4)
    (Nat.or_lt_two_pow (n := 4) (Nat.or_lt_two_pow (n := 4) h0 h1) h2) h3

theorem permMask_or (σ : Equiv.Perm (Fin 4)) (a b : Nat) :
    permMask σ (a ||| b) = permMask σ a ||| permMask σ b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 4
  · rw [Nat.testBit_or, testBit_eq_shr_and, testBit_eq_shr_and, testBit_eq_shr_and]
    set c : Fin 4 := σ.symm ⟨k, hk⟩
    have hc : (σ c).val = k := by simp [c]
    rw [← hc, permMask_bit, permMask_bit, permMask_bit]
    rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
    have ha := and_one_eq_zero_or_one (a >>> c.val)
    have hb := and_one_eq_zero_or_one (b >>> c.val)
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  · have hlt1 : permMask σ (a ||| b) < 2 ^ k := lt_two_pow_of_lt16 (permMask_lt16 σ _) hk
    have hlt2 : permMask σ a < 2 ^ k := lt_two_pow_of_lt16 (permMask_lt16 σ _) hk
    have hlt3 : permMask σ b < 2 ^ k := lt_two_pow_of_lt16 (permMask_lt16 σ _) hk
    rw [Nat.testBit_or, Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow hlt3]
    rfl

theorem permMask_singleton (σ : Equiv.Perm (Fin 4)) (c : Fin 4) :
    permMask σ (1 <<< c.val) = 1 <<< (σ c).val := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 4
  · rw [testBit_eq_shr_and, testBit_eq_shr_and]
    set d : Fin 4 := σ.symm ⟨k, hk⟩
    have hd : (σ d).val = k := by simp [d]
    rw [← hd, permMask_bit]
    by_cases hdc : d = c
    · subst hdc
      have h1 : ∀ n : Nat, (((1 <<< n) >>> n) &&& 1) = 1 := by
        intro n; rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul, Nat.div_self (Nat.two_pow_pos n)]; decide
      rw [h1, h1]
    · have hne1 : d.val ≠ c.val := fun h => hdc (Fin.ext h)
      have hne2 : (σ d).val ≠ (σ c).val := fun h => hdc (σ.injective (Fin.ext h))
      have h0 : ∀ a b : Fin 4, a.val ≠ b.val → (((1 <<< b.val) >>> a.val) &&& 1) = 0 := by
        intro a b hab; revert hab; fin_cases a <;> fin_cases b <;> decide
      rw [h0 d c hne1, h0 (σ d) (σ c) hne2]
  · have hlt1 : permMask σ (1 <<< c.val) < 2 ^ k := lt_two_pow_of_lt16 (permMask_lt16 σ _) hk
    have hlt2 : 1 <<< (σ c).val < 2 ^ k := by
      have : 1 <<< (σ c).val < 16 := by
        have := (σ c).isLt; generalize (σ c).val = j at *; interval_cases j <;> decide
      exact lt_two_pow_of_lt16 this hk
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem permMask_eq_zero_iff (σ : Equiv.Perm (Fin 4)) {m : Nat} (hm : m < 16) :
    permMask σ m = 0 ↔ m = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < 4
    · have hb := permMask_bit σ m ⟨k, hk⟩
      rw [h, Nat.zero_shiftRight, Nat.zero_and] at hb
      rw [testBit_eq_shr_and, ← hb]
      rfl
    · exact Nat.testBit_lt_two_pow (lt_two_pow_of_lt16 hm hk)
  · intro h; subst h; exact permMask_zero σ

theorem permMask_eq_15_iff (σ : Equiv.Perm (Fin 4)) (m : Nat) :
    (permMask σ m &&& 15) = 15 ↔ (m &&& 15) = 15 := by
  have hall : ∀ x : Nat, (x &&& 15) = 15 ↔
      ((x >>> 0) &&& 1 = 1 ∧ (x >>> 1) &&& 1 = 1 ∧ (x >>> 2) &&& 1 = 1 ∧ (x >>> 3) &&& 1 = 1) := by
    intro x
    constructor
    · intro hx
      have hget : ∀ k, k < 4 → (x >>> k) &&& 1 = 1 := by
        intro k hk
        have h := congrArg (fun t => t.testBit k) hx
        rw [Nat.testBit_and] at h
        have h15k : (15 : Nat).testBit k = true := by interval_cases k <;> decide
        rw [h15k, Bool.and_true, testBit_eq_shr_and, beq_iff_eq] at h
        exact h
      exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)⟩
    · intro ⟨h0, h1, h2, h3⟩
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < 4
      · rw [Nat.testBit_and]
        interval_cases k
        · rw [testBit_eq_shr_and, h0]; rfl
        · rw [testBit_eq_shr_and, h1]; rfl
        · rw [testBit_eq_shr_and, h2]; rfl
        · rw [testBit_eq_shr_and, h3]; rfl
      · have hlt1 : x &&& 15 < 2 ^ k :=
          lt_two_pow_of_lt16 (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) hk
        have hlt2 : 15 < 2 ^ k := lt_two_pow_of_lt16 (by decide) hk
        rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  rw [hall, hall]
  constructor
  · intro ⟨h0, h1, h2, h3⟩
    have hget : ∀ c : Fin 4, ((m >>> c.val) &&& 1) = 1 := by
      intro c; rw [← permMask_bit σ m c]
      have := (σ c).isLt; generalize (σ c).val = j at *
      interval_cases j <;> assumption
    exact ⟨hget 0, hget 1, hget 2, hget 3⟩
  · intro ⟨h0, h1, h2, h3⟩
    have hget : ∀ j : Fin 4, ((permMask σ m >>> j.val) &&& 1) = 1 := by
      intro j
      have hj : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
      rw [hj, permMask_bit]
      have := (σ.symm j).isLt; generalize (σ.symm j).val = c at *
      interval_cases c <;> assumption
    exact ⟨hget 0, hget 1, hget 2, hget 3⟩

theorem extendArm4_perm (σ : Equiv.Perm (Fin 4)) (a0 a1 a2 a3 a4 l0 l1 l2 l3 : Nat) {c : Nat} (hc : c < 4) :
    extendArm4 a0 a1 a2 a3 a4 (permLet σ l0) (permLet σ l1) (permLet σ l2) (permLet σ l3) (permLet σ c) =
      extendArm4 a0 a1 a2 a3 a4 l0 l1 l2 l3 c := by
  unfold extendArm4
  simp only [permLet_eq_iff σ hc]

theorem extendArm3_perm (σ : Equiv.Perm (Fin 4)) (a0 a1 a2 a3 l0 l1 l2 : Nat) {c : Nat} (hc : c < 4) :
    extendArm3 a0 a1 a2 a3 (permLet σ l0) (permLet σ l1) (permLet σ l2) (permLet σ c) =
      extendArm3 a0 a1 a2 a3 l0 l1 l2 c := by
  unfold extendArm3
  simp only [permLet_eq_iff σ hc]

theorem extBlocked4_perm (σ : Equiv.Perm (Fin 4)) (a0 a1 a2 a3 a4 l0 l1 l2 l3 : Nat) :
    extBlocked4 a0 a1 a2 a3 a4 (permLet σ l0) (permLet σ l1) (permLet σ l2) (permLet σ l3) =
      permMask σ (extBlocked4 a0 a1 a2 a3 a4 l0 l1 l2 l3) := by
  have hbit : ∀ (u0 u1 u2 u3 : Nat) (d : Fin 4),
      ((extBlocked4 a0 a1 a2 a3 a4 u0 u1 u2 u3 >>> d.val) &&& 1) =
        if 4 < (extendArm4 a0 a1 a2 a3 a4 u0 u1 u2 u3 d.val).2.2.2.2 then 1 else 0 := by
    intro u0 u1 u2 u3 d
    unfold extBlocked4
    fin_cases d <;> (split_ifs <;> decide)
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 4
  · rw [testBit_eq_shr_and, testBit_eq_shr_and]
    set c : Fin 4 := σ.symm ⟨k, hk⟩
    have hc : (σ c).val = k := by simp [c]
    rw [← hc, permMask_bit]
    have hL := hbit (permLet σ l0) (permLet σ l1) (permLet σ l2) (permLet σ l3) (σ c)
    have hR := hbit l0 l1 l2 l3 c
    have hsc : (σ c).val = permLet σ c.val := by simp [permLet, c.isLt]
    rw [hL, hR, hsc, extendArm4_perm σ a0 a1 a2 a3 a4 l0 l1 l2 l3 c.isLt]
  · have hlt1 : extBlocked4 a0 a1 a2 a3 a4 (permLet σ l0) (permLet σ l1) (permLet σ l2) (permLet σ l3) < 2 ^ k := by
      have : extBlocked4 a0 a1 a2 a3 a4 (permLet σ l0) (permLet σ l1) (permLet σ l2) (permLet σ l3) < 16 := by
        unfold extBlocked4; split_ifs <;> decide
      exact lt_two_pow_of_lt16 this hk
    have hlt2 : permMask σ (extBlocked4 a0 a1 a2 a3 a4 l0 l1 l2 l3) < 2 ^ k :=
      lt_two_pow_of_lt16 (permMask_lt16 σ _) hk
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem extBlocked3_perm (σ : Equiv.Perm (Fin 4)) (a0 a1 a2 a3 l0 l1 l2 : Nat) :
    extBlocked3 a0 a1 a2 a3 (permLet σ l0) (permLet σ l1) (permLet σ l2) =
      permMask σ (extBlocked3 a0 a1 a2 a3 l0 l1 l2) := by
  have hbit : ∀ (u0 u1 u2 : Nat) (d : Fin 4),
      ((extBlocked3 a0 a1 a2 a3 u0 u1 u2 >>> d.val) &&& 1) =
        if 3 < (extendArm3 a0 a1 a2 a3 u0 u1 u2 d.val).2.2.2 then 1 else 0 := by
    intro u0 u1 u2 d
    unfold extBlocked3
    fin_cases d <;> (split_ifs <;> decide)
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 4
  · rw [testBit_eq_shr_and, testBit_eq_shr_and]
    set c : Fin 4 := σ.symm ⟨k, hk⟩
    have hc : (σ c).val = k := by simp [c]
    rw [← hc, permMask_bit]
    have hL := hbit (permLet σ l0) (permLet σ l1) (permLet σ l2) (σ c)
    have hR := hbit l0 l1 l2 c
    have hsc : (σ c).val = permLet σ c.val := by simp [permLet, c.isLt]
    rw [hL, hR, hsc, extendArm3_perm σ a0 a1 a2 a3 l0 l1 l2 c.isLt]
  · have hlt1 : extBlocked3 a0 a1 a2 a3 (permLet σ l0) (permLet σ l1) (permLet σ l2) < 2 ^ k := by
      have : extBlocked3 a0 a1 a2 a3 (permLet σ l0) (permLet σ l1) (permLet σ l2) < 16 := by
        unfold extBlocked3; split_ifs <;> decide
      exact lt_two_pow_of_lt16 this hk
    have hlt2 : permMask σ (extBlocked3 a0 a1 a2 a3 l0 l1 l2) < 2 ^ k :=
      lt_two_pow_of_lt16 (permMask_lt16 σ _) hk
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]


def stGet (st : Nat × Nat × Nat × Nat × Nat) (c : Fin 4) : Nat :=
  match c.val with
  | 0 => st.1
  | 1 => st.2.1
  | 2 => st.2.2.1
  | _ => st.2.2.2.1

def stValid (st : Nat × Nat × Nat × Nat × Nat) : Prop :=
  st.2.2.2.2 ≤ 4 ∧
  (∀ c : Fin 4, stGet st c < st.2.2.2.2 ∨ stGet st c = 4) ∧
  (∀ c1 c2 : Fin 4, stGet st c1 < 4 → stGet st c1 = stGet st c2 → c1 = c2) ∧
  (∀ j : Nat, j < st.2.2.2.2 → ∃ c : Fin 4, stGet st c = j)

theorem stValid_init : stValid (4, 4, 4, 4, 0) := by
  unfold stValid; dsimp only
  refine ⟨by omega, fun c => Or.inr (by fin_cases c <;> rfl),
    fun c1 _ h1 => by fin_cases c1 <;> simp [stGet] at h1,
    fun j hj => by omega⟩

theorem mapAssign_spec (st : Nat × Nat × Nat × Nat × Nat) (hv : stValid st) (ch : Nat) :
    let res := mapAssign st ch
    stValid res.1 ∧
    (∀ c : Fin 4, stGet st c < 4 → stGet res.1 c = stGet st c) ∧
    (∀ hc : ch < 4, res.2 = stGet res.1 ⟨ch, hc⟩ ∧ res.2 < 4) ∧
    (¬ ch < 4 → res.1 = st ∧ res.2 = 4) := by
  rcases st with ⟨m0, m1, m2, m3, nxt⟩
  dsimp only [stValid] at hv
  rcases hv with ⟨hnxt, hbd, hinj, hsurj⟩
  have hlt_of_unassigned : ∀ c : Fin 4, stGet (m0, m1, m2, m3, nxt) c = 4 → nxt < 4 := by
    intro c hc
    by_contra hge
    have h4 : nxt = 4 := by omega
    subst h4
    obtain ⟨c0, h0⟩ := hsurj 0 (by omega)
    obtain ⟨c1, h1⟩ := hsurj 1 (by omega)
    obtain ⟨c2, h2⟩ := hsurj 2 (by omega)
    obtain ⟨c3, h3⟩ := hsurj 3 (by omega)
    have : c = c0 ∨ c = c1 ∨ c = c2 ∨ c = c3 := by
      have hv01 : c0.val ≠ c1.val := fun h => by rw [Fin.ext h] at h0; omega
      have hv02 : c0.val ≠ c2.val := fun h => by rw [Fin.ext h] at h0; omega
      have hv03 : c0.val ≠ c3.val := fun h => by rw [Fin.ext h] at h0; omega
      have hv12 : c1.val ≠ c2.val := fun h => by rw [Fin.ext h] at h1; omega
      have hv13 : c1.val ≠ c3.val := fun h => by rw [Fin.ext h] at h1; omega
      have hv23 : c2.val ≠ c3.val := fun h => by rw [Fin.ext h] at h2; omega
      have hval : c.val = c0.val ∨ c.val = c1.val ∨ c.val = c2.val ∨ c.val = c3.val := by
        have := c.isLt; have := c0.isLt; have := c1.isLt; have := c2.isLt; have := c3.isLt; omega
      rcases hval with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rcases this with rfl | rfl | rfl | rfl <;> omega
  match ch with
  | 0 =>
    simp only [mapAssign]
    split_ifs with h0
    · refine ⟨⟨hnxt, hbd, hinj, hsurj⟩, fun _ _ => rfl, fun _ => ⟨rfl, h0⟩, fun h => absurd (by omega) h⟩
    · dsimp only [stValid]
      have hm0 : m0 = 4 := by rcases hbd 0 with h | h <;> simp [stGet] at h <;> omega
      have hnxt_lt : nxt < 4 := hlt_of_unassigned 0 (by simpa [stGet] using hm0)
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_, fun _ => ⟨rfl, hnxt_lt⟩, fun h => absurd (by omega) h⟩
      · intro c; fin_cases c
        · left; simp [stGet]
        · rcases hbd 1 with h | h <;> simp [stGet] at h ⊢ <;> omega
        · rcases hbd 2 with h | h <;> simp [stGet] at h ⊢ <;> omega
        · rcases hbd 3 with h | h <;> simp [stGet] at h ⊢ <;> omega
      · intro c1 c2 hlt heq
        fin_cases c1 <;> fin_cases c2 <;> simp [stGet] at hlt heq ⊢
        · rcases hbd 1 with h | h <;> simp [stGet] at h <;> omega
        · rcases hbd 2 with h | h <;> simp [stGet] at h <;> omega
        · rcases hbd 3 with h | h <;> simp [stGet] at h <;> omega
        · rcases hbd 1 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 1 2 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · exact absurd (hinj 1 3 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 2 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 2 1 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · exact absurd (hinj 2 3 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 3 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 3 1 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · exact absurd (hinj 3 2 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
      · intro j hj
        by_cases hjeq : j = nxt
        · exact ⟨0, by simp [stGet, hjeq]⟩
        · obtain ⟨c, hc⟩ := hsurj j (by omega)
          refine ⟨c, ?_⟩
          fin_cases c <;> simp [stGet] at hc ⊢ <;> omega
      · intro c hc; fin_cases c <;> simp [stGet] at hc ⊢; omega
  | 1 =>
    simp only [mapAssign]
    split_ifs with h1
    · refine ⟨⟨hnxt, hbd, hinj, hsurj⟩, fun _ _ => rfl, fun _ => ⟨rfl, h1⟩, fun h => absurd (by omega) h⟩
    · dsimp only [stValid]
      have hm1 : m1 = 4 := by rcases hbd 1 with h | h <;> simp [stGet] at h <;> omega
      have hnxt_lt : nxt < 4 := hlt_of_unassigned 1 (by simpa [stGet] using hm1)
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_, fun _ => ⟨rfl, hnxt_lt⟩, fun h => absurd (by omega) h⟩
      · intro c; fin_cases c
        · rcases hbd 0 with h | h <;> simp [stGet] at h ⊢ <;> omega
        · left; simp [stGet]
        · rcases hbd 2 with h | h <;> simp [stGet] at h ⊢ <;> omega
        · rcases hbd 3 with h | h <;> simp [stGet] at h ⊢ <;> omega
      · intro c1 c2 hlt heq
        fin_cases c1 <;> fin_cases c2 <;> simp [stGet] at hlt heq ⊢
        · rcases hbd 0 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 0 2 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · exact absurd (hinj 0 3 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 0 with h | h <;> simp [stGet] at h <;> omega
        · rcases hbd 2 with h | h <;> simp [stGet] at h <;> omega
        · rcases hbd 3 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 2 0 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 2 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 2 3 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · exact absurd (hinj 3 0 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 3 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 3 2 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
      · intro j hj
        by_cases hjeq : j = nxt
        · exact ⟨1, by simp [stGet, hjeq]⟩
        · obtain ⟨c, hc⟩ := hsurj j (by omega)
          refine ⟨c, ?_⟩
          fin_cases c <;> simp [stGet] at hc ⊢ <;> omega
      · intro c hc; fin_cases c <;> simp [stGet] at hc ⊢; omega
  | 2 =>
    simp only [mapAssign]
    split_ifs with h2
    · refine ⟨⟨hnxt, hbd, hinj, hsurj⟩, fun _ _ => rfl, fun _ => ⟨rfl, h2⟩, fun h => absurd (by omega) h⟩
    · dsimp only [stValid]
      have hm2 : m2 = 4 := by rcases hbd 2 with h | h <;> simp [stGet] at h <;> omega
      have hnxt_lt : nxt < 4 := hlt_of_unassigned 2 (by simpa [stGet] using hm2)
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_, fun _ => ⟨rfl, hnxt_lt⟩, fun h => absurd (by omega) h⟩
      · intro c; fin_cases c
        · rcases hbd 0 with h | h <;> simp [stGet] at h ⊢ <;> omega
        · rcases hbd 1 with h | h <;> simp [stGet] at h ⊢ <;> omega
        · left; simp [stGet]
        · rcases hbd 3 with h | h <;> simp [stGet] at h ⊢ <;> omega
      · intro c1 c2 hlt heq
        fin_cases c1 <;> fin_cases c2 <;> simp [stGet] at hlt heq ⊢
        · exact absurd (hinj 0 1 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 0 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 0 3 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · exact absurd (hinj 1 0 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 1 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 1 3 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 0 with h | h <;> simp [stGet] at h <;> omega
        · rcases hbd 1 with h | h <;> simp [stGet] at h <;> omega
        · rcases hbd 3 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 3 0 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · exact absurd (hinj 3 1 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 3 with h | h <;> simp [stGet] at h <;> omega
      · intro j hj
        by_cases hjeq : j = nxt
        · exact ⟨2, by simp [stGet, hjeq]⟩
        · obtain ⟨c, hc⟩ := hsurj j (by omega)
          refine ⟨c, ?_⟩
          fin_cases c <;> simp [stGet] at hc ⊢ <;> omega
      · intro c hc; fin_cases c <;> simp [stGet] at hc ⊢; omega
  | 3 =>
    simp only [mapAssign]
    split_ifs with h3
    · refine ⟨⟨hnxt, hbd, hinj, hsurj⟩, fun _ _ => rfl, fun _ => ⟨rfl, h3⟩, fun h => absurd (by omega) h⟩
    · dsimp only [stValid]
      have hm3 : m3 = 4 := by rcases hbd 3 with h | h <;> simp [stGet] at h <;> omega
      have hnxt_lt : nxt < 4 := hlt_of_unassigned 3 (by simpa [stGet] using hm3)
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_, fun _ => ⟨rfl, hnxt_lt⟩, fun h => absurd (by omega) h⟩
      · intro c; fin_cases c
        · rcases hbd 0 with h | h <;> simp [stGet] at h ⊢ <;> omega
        · rcases hbd 1 with h | h <;> simp [stGet] at h ⊢ <;> omega
        · rcases hbd 2 with h | h <;> simp [stGet] at h ⊢ <;> omega
        · left; simp [stGet]
      · intro c1 c2 hlt heq
        fin_cases c1 <;> fin_cases c2 <;> simp [stGet] at hlt heq ⊢
        · exact absurd (hinj 0 1 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · exact absurd (hinj 0 2 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 0 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 1 0 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · exact absurd (hinj 1 2 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 1 with h | h <;> simp [stGet] at h <;> omega
        · exact absurd (hinj 2 0 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · exact absurd (hinj 2 1 (by simpa [stGet] using hlt) (by simpa [stGet] using heq)) (by decide)
        · rcases hbd 2 with h | h <;> simp [stGet] at h <;> omega
        · rcases hbd 0 with h | h <;> simp [stGet] at h <;> omega
        · rcases hbd 1 with h | h <;> simp [stGet] at h <;> omega
        · rcases hbd 2 with h | h <;> simp [stGet] at h <;> omega
      · intro j hj
        by_cases hjeq : j = nxt
        · exact ⟨3, by simp [stGet, hjeq]⟩
        · obtain ⟨c, hc⟩ := hsurj j (by omega)
          refine ⟨c, ?_⟩
          fin_cases c <;> simp [stGet] at hc ⊢ <;> omega
      · intro c hc; fin_cases c <;> simp [stGet] at hc ⊢; omega
  | _ + 4 =>
    refine ⟨⟨hnxt, hbd, hinj, hsurj⟩, fun _ _ => rfl, fun h => absurd h (by omega), fun _ => ⟨rfl, rfl⟩⟩

def finishSt (st : Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat × Nat :=
  let (st, _) := mapAssign st 0
  let (st, _) := mapAssign st 1
  let (st, _) := mapAssign st 2
  (mapAssign st 3).1

theorem finishSt_spec (st : Nat × Nat × Nat × Nat × Nat) (hv : stValid st) :
    let stF := finishSt st
    stValid stF ∧
    (∀ c : Fin 4, stGet stF c < 4) ∧
    (∀ c : Fin 4, stGet st c < 4 → stGet stF c = stGet st c) := by
  dsimp only [finishSt]
  obtain ⟨hv0, hkeep0, h0, _⟩ := mapAssign_spec st hv 0
  obtain ⟨hv1, hkeep1, h1, _⟩ := mapAssign_spec (mapAssign st 0).1 hv0 1
  obtain ⟨hv2, hkeep2, h2, _⟩ := mapAssign_spec (mapAssign (mapAssign st 0).1 1).1 hv1 2
  obtain ⟨hv3, hkeep3, h3, _⟩ := mapAssign_spec (mapAssign (mapAssign (mapAssign st 0).1 1).1 2).1 hv2 3
  have hall : ∀ c : Fin 4, stGet (mapAssign (mapAssign (mapAssign (mapAssign st 0).1 1).1 2).1 3).1 c < 4 := by
    intro c
    fin_cases c
    · have h0' : stGet (mapAssign st 0).1 0 < 4 := by
        have ⟨he, hl⟩ := h0 (by decide); exact he ▸ hl
      change stGet _ 0 < 4
      have h01 : stGet (mapAssign (mapAssign st 0).1 1).1 0 < 4 := by rw [hkeep1 0 h0']; exact h0'
      have h02 : stGet (mapAssign (mapAssign (mapAssign st 0).1 1).1 2).1 0 < 4 := by rw [hkeep2 0 h01]; exact h01
      rw [hkeep3 0 h02]; exact h02
    · have h1' : stGet (mapAssign (mapAssign st 0).1 1).1 1 < 4 := by
        have ⟨he, hl⟩ := h1 (by decide); exact he ▸ hl
      change stGet _ 1 < 4
      rw [hkeep3 1 (by rw [hkeep2 1 h1']; exact h1'), hkeep2 1 h1']; exact h1'
    · have h2' : stGet (mapAssign (mapAssign (mapAssign st 0).1 1).1 2).1 2 < 4 := by
        have ⟨he, hl⟩ := h2 (by decide); exact he ▸ hl
      change stGet _ 2 < 4
      rw [hkeep3 2 h2']; exact h2'
    · have h3' : stGet (mapAssign (mapAssign (mapAssign (mapAssign st 0).1 1).1 2).1 3).1 3 < 4 := by
        have ⟨he, hl⟩ := h3 (by decide); exact he ▸ hl
      exact h3'
  refine ⟨hv3, hall, fun c hc => ?_⟩
  have h1c := hkeep0 c hc
  have h2c := hkeep1 c (by rw [h1c]; exact hc)
  have h3c := hkeep2 c (by rw [h2c, h1c]; exact hc)
  have h4c := hkeep3 c (by rw [h3c, h2c, h1c]; exact hc)
  omega

noncomputable def stToPerm (st : Nat × Nat × Nat × Nat × Nat) (hv : stValid st) : Equiv.Perm (Fin 4) := by
  have hs := finishSt_spec st hv
  let f : Fin 4 → Fin 4 := fun c => ⟨stGet (finishSt st) c, hs.2.1 c⟩
  have hinj : Function.Injective f := by
    intro c1 c2 h
    exact hs.1.2.2.1 c1 c2 (hs.2.1 c1) (congrArg Fin.val h)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

theorem stToPerm_apply_of_assigned (st : Nat × Nat × Nat × Nat × Nat) (hv : stValid st)
    (c : Fin 4) (h : stGet st c < 4) :
    (stToPerm st hv c).val = stGet st c := by
  simp only [stToPerm]
  exact (finishSt_spec st hv).2.2 c h

theorem decodeState_packState (xd0 xd1 xd2 xd3 xl0 xl1 xl2 xl3 yd0 yd1 yd2 yl0 yl1 yl2 vm um : Nat)
    (hxd0 : xd0 < 2) (hxd1 : xd1 < 2) (hxd2 : xd2 < 2) (hxd3 : xd3 < 2)
    (hxl0 : xl0 < 5) (hxl1 : xl1 < 5) (hxl2 : xl2 < 5) (hxl3 : xl3 < 5)
    (hyd0 : yd0 < 2) (hyd1 : yd1 < 2) (hyd2 : yd2 < 2)
    (hyl0 : yl0 < 5) (hyl1 : yl1 < 5) (hyl2 : yl2 < 5)
    (hvm : vm < 16) (hum : um < 16) :
    let ds := decodeState (packState xd0 xd1 xd2 xd3 xl0 xl1 xl2 xl3 yd0 yd1 yd2 yl0 yl1 yl2 vm um)
    ds.ax4 = 4 ∧ ds.ax3 = 4 - xd3 ∧ ds.ax2 = 4 - xd3 - xd2 ∧
    ds.ax1 = 4 - xd3 - xd2 - xd1 ∧ ds.ax0 = 4 - xd3 - xd2 - xd1 - xd0 ∧
    ds.xl0 = xl0 ∧ ds.xl1 = xl1 ∧ ds.xl2 = xl2 ∧ ds.xl3 = xl3 ∧
    ds.ay3 = 3 ∧ ds.ay2 = 3 - yd2 ∧ ds.ay1 = 3 - yd2 - yd1 ∧ ds.ay0 = 3 - yd2 - yd1 - yd0 ∧
    ds.yl0 = yl0 ∧ ds.yl1 = yl1 ∧ ds.yl2 = yl2 ∧
    ds.um = um ∧
    ds.veM = (vm ||| extBlocked3 ds.ay0 ds.ay1 ds.ay2 ds.ay3 yl0 yl1 yl2) ∧
    ds.ucf = (um ||| extBlocked4 ds.ax0 ds.ax1 ds.ax2 ds.ax3 ds.ax4 xl0 xl1 xl2 xl3) := by
  set xd := xd0 + 2 * (xd1 + 2 * (xd2 + 2 * xd3))
  set cxl := xl0 + 5 * (xl1 + 5 * (xl2 + 5 * xl3))
  set yd := yd0 + 2 * (yd1 + 2 * yd2)
  set cyl := yl0 + 5 * (yl1 + 5 * yl2)
  set r4 := xd * 625 + cxl
  set r3 := r4 * 8 + yd
  set r2 := r3 * 125 + cyl
  set r1 := r2 * 16 + vm
  set r0 := r1 * 16 + um
  have hcxl_lt : cxl < 625 := by dsimp only [cxl]; omega
  have hyd_lt : yd < 8 := by dsimp only [yd]; omega
  have hcyl_lt : cyl < 125 := by dsimp only [cyl]; omega
  have hand15 : ∀ n : Nat, n &&& 15 = n % 16 := fun n => Nat.and_two_pow_sub_one_eq_mod n 4
  have hand7 : ∀ n : Nat, n &&& 7 = n % 8 := fun n => Nat.and_two_pow_sub_one_eq_mod n 3
  have hand1 : ∀ n : Nat, n &&& 1 = n % 2 := fun n => Nat.and_one_is_mod n
  have hsub : packState xd0 xd1 xd2 xd3 xl0 xl1 xl2 xl3 yd0 yd1 yd2 yl0 yl1 yl2 vm um - 1 = r0 :=
    Nat.add_sub_cancel r0 1
  have hr0m : r0 &&& 15 = um := by rw [hand15]; dsimp only [r0]; omega
  have hr0d : r0 >>> 4 = r1 := by rw [Nat.shiftRight_eq_div_pow]; dsimp only [r0]; omega
  have hr1m : r1 &&& 15 = vm := by rw [hand15]; dsimp only [r1]; omega
  have hr1d : r1 >>> 4 = r2 := by rw [Nat.shiftRight_eq_div_pow]; dsimp only [r1]; omega
  have hr2m : r2 % 125 = cyl := by dsimp only [r2]; omega
  have hr2d : r2 / 125 = r3 := by dsimp only [r2]; omega
  have hr3m : r3 &&& 7 = yd := by rw [hand7]; dsimp only [r3]; omega
  have hr3d : r3 >>> 3 = r4 := by rw [Nat.shiftRight_eq_div_pow]; dsimp only [r3]; omega
  have hr4m : r4 % 625 = cxl := by dsimp only [r4]; omega
  have hr4d : r4 / 625 = xd := by dsimp only [r4]; omega
  have hxd0' : xd &&& 1 = xd0 := by rw [hand1]; dsimp only [xd]; omega
  have hxd1' : (xd >>> 1) &&& 1 = xd1 := by rw [hand1, Nat.shiftRight_eq_div_pow]; dsimp only [xd]; omega
  have hxd2' : (xd >>> 2) &&& 1 = xd2 := by rw [hand1, Nat.shiftRight_eq_div_pow]; dsimp only [xd]; omega
  have hxd3' : (xd >>> 3) &&& 1 = xd3 := by rw [hand1, Nat.shiftRight_eq_div_pow]; dsimp only [xd]; omega
  have hxl0' : cxl % 5 = xl0 := by dsimp only [cxl]; omega
  have hxl1' : (cxl / 5) % 5 = xl1 := by dsimp only [cxl]; omega
  have hxl2' : ((cxl / 5) / 5) % 5 = xl2 := by dsimp only [cxl]; omega
  have hxl3' : ((cxl / 5) / 5) / 5 = xl3 := by dsimp only [cxl]; omega
  have hyd0' : yd &&& 1 = yd0 := by rw [hand1]; dsimp only [yd]; omega
  have hyd1' : (yd >>> 1) &&& 1 = yd1 := by rw [hand1, Nat.shiftRight_eq_div_pow]; dsimp only [yd]; omega
  have hyd2' : (yd >>> 2) &&& 1 = yd2 := by rw [hand1, Nat.shiftRight_eq_div_pow]; dsimp only [yd]; omega
  have hyl0' : cyl % 5 = yl0 := by dsimp only [cyl]; omega
  have hyl1' : (cyl / 5) % 5 = yl1 := by dsimp only [cyl]; omega
  have hyl2' : (cyl / 5) / 5 = yl2 := by dsimp only [cyl]; omega
  dsimp only [decodeState]
  simp only [hsub, hr0m, hr0d, hr1m, hr1d, hr2m, hr2d, hr3m, hr3d, hr4m, hr4d,
    hxd0', hxd1', hxd2', hxd3', hxl0', hxl1', hxl2', hxl3', hyd0', hyd1', hyd2', hyl0', hyl1', hyl2',
    and_self]


theorem extendArm4_erase0 (a0 a1 a2 a3 a4 l0 l0' l1 l2 l3 c : Nat) (h01 : a1 = a0 + 1) :
    extendArm4 a0 a1 a2 a3 a4 l0' l1 l2 l3 c = extendArm4 a0 a1 a2 a3 a4 l0 l1 l2 l3 c := by
  unfold extendArm4
  have hn1 : (if (l0' == c) = true then a0 + 1 else Nat.max a1 a0) = a1 := by
    simp only [Nat.max_def]; split_ifs <;> omega
  have hn1' : (if (l0 == c) = true then a0 + 1 else Nat.max a1 a0) = a1 := by
    simp only [Nat.max_def]; split_ifs <;> omega
  simp only [hn1, hn1']

theorem extendArm4_erase1 (a0 a1 a2 a3 a4 l0 l1 l1' l2 l3 c : Nat)
    (h01 : a1 = a0 + 1) (h12 : a2 = a1 + 1) :
    extendArm4 a0 a1 a2 a3 a4 l0 l1' l2 l3 c = extendArm4 a0 a1 a2 a3 a4 l0 l1 l2 l3 c := by
  unfold extendArm4
  have hn1 : (if (l0 == c) = true then a0 + 1 else Nat.max a1 a0) = a1 := by
    simp only [Nat.max_def]; split_ifs <;> omega
  have hn2 : (if (l1' == c) = true then a1 + 1 else Nat.max a2 a1) = a2 := by
    simp only [Nat.max_def]; split_ifs <;> omega
  have hn2' : (if (l1 == c) = true then a1 + 1 else Nat.max a2 a1) = a2 := by
    simp only [Nat.max_def]; split_ifs <;> omega
  simp only [hn1, hn2, hn2']

theorem extendArm3_erase0 (a0 a1 a2 a3 l0 l0' l1 l2 c : Nat) (h01 : a1 = a0 + 1) :
    extendArm3 a0 a1 a2 a3 l0' l1 l2 c = extendArm3 a0 a1 a2 a3 l0 l1 l2 c := by
  unfold extendArm3
  have hn1 : (if (l0' == c) = true then a0 + 1 else Nat.max a1 a0) = a1 := by
    simp only [Nat.max_def]; split_ifs <;> omega
  have hn1' : (if (l0 == c) = true then a0 + 1 else Nat.max a1 a0) = a1 := by
    simp only [Nat.max_def]; split_ifs <;> omega
  simp only [hn1, hn1']

theorem extBlocked4_erase (a0 a1 a2 a3 a4 l0 l1 l2 l3 : Nat) :
    let xd0 := if a1 - a0 == 1 then 1 else 0
    let xd1 := if a2 - a1 == 1 then 1 else 0
    let l0' := if xd0 == 1 then 4 else l0
    let l1' := if xd0 == 1 && xd1 == 1 then 4 else l1
    a0 ≤ a1 → a1 ≤ a2 →
    extBlocked4 a0 a1 a2 a3 a4 l0' l1' l2 l3 = extBlocked4 a0 a1 a2 a3 a4 l0 l1 l2 l3 := by
  intro xd0 xd1 l0' l1' h01 h12
  unfold extBlocked4
  have hstep : ∀ c : Nat,
      extendArm4 a0 a1 a2 a3 a4 l0' l1' l2 l3 c = extendArm4 a0 a1 a2 a3 a4 l0 l1 l2 l3 c := by
    intro c
    by_cases h1 : a1 - a0 = 1
    · have ha1 : a1 = a0 + 1 := by omega
      have hxd0 : xd0 = 1 := by simp [xd0, h1]
      have hl0' : l0' = 4 := by simp [l0', hxd0]
      by_cases h2 : a2 - a1 = 1
      · have ha2 : a2 = a1 + 1 := by omega
        have hxd1 : xd1 = 1 := by simp [xd1, h2]
        have hl1' : l1' = 4 := by simp [l1', hxd0, hxd1]
        rw [hl0', hl1', extendArm4_erase0 a0 a1 a2 a3 a4 l0 4 4 l2 l3 c ha1,
            extendArm4_erase1 a0 a1 a2 a3 a4 l0 l1 4 l2 l3 c ha1 ha2]
      · have hxd1 : xd1 = 0 := by simp [xd1, h2]
        have hl1' : l1' = l1 := by simp [l1', hxd0, hxd1]
        rw [hl0', hl1', extendArm4_erase0 a0 a1 a2 a3 a4 l0 4 l1 l2 l3 c ha1]
    · have hxd0 : xd0 = 0 := by simp [xd0, h1]
      have hl0' : l0' = l0 := by simp [l0', hxd0]
      have hl1' : l1' = l1 := by simp [l1', hxd0]
      rw [hl0', hl1']
  simp only [hstep]

theorem extBlocked3_erase (a0 a1 a2 a3 l0 l1 l2 : Nat) (h01 : a0 ≤ a1) :
    let yd0 := if a1 - a0 == 1 then 1 else 0
    let l0' := if yd0 == 1 then 4 else l0
    extBlocked3 a0 a1 a2 a3 l0' l1 l2 = extBlocked3 a0 a1 a2 a3 l0 l1 l2 := by
  intro yd0 l0'
  unfold extBlocked3
  have hstep : ∀ c : Nat, extendArm3 a0 a1 a2 a3 l0' l1 l2 c = extendArm3 a0 a1 a2 a3 l0 l1 l2 c := by
    intro c
    by_cases h1 : a1 - a0 = 1
    · have ha1 : a1 = a0 + 1 := by omega
      have hl0' : l0' = 4 := by simp [l0', yd0, h1]
      rw [hl0', extendArm3_erase0 a0 a1 a2 a3 l0 4 l1 l2 c ha1]
    · have hl0' : l0' = l0 := by simp [l0', yd0, h1]
      rw [hl0']
  simp only [hstep]


theorem mapMaskBit_spec (st : Nat × Nat × Nat × Nat × Nat) (hv : stValid st)
    (mask ch acc : Nat) (hch : ch < 4) :
    let res := mapMaskBit st mask ch acc
    stValid res.1 ∧
    (∀ c : Fin 4, stGet st c < 4 → stGet res.1 c = stGet st c) ∧
    (((mask >>> ch) &&& 1) = 1 →
      stGet res.1 ⟨ch, hch⟩ < 4 ∧ res.2 = (acc ||| (1 <<< stGet res.1 ⟨ch, hch⟩))) ∧
    (((mask >>> ch) &&& 1) ≠ 1 → res.1 = st ∧ res.2 = acc) := by
  dsimp only [mapMaskBit]
  by_cases hbit : ((mask >>> ch) &&& 1) = 1
  · simp only [hbit, beq_self_eq_true, ↓reduceIte]
    obtain ⟨hv', hkeep, hlt, _⟩ := mapAssign_spec st hv ch
    obtain ⟨heq, hlt4⟩ := hlt hch
    refine ⟨hv', hkeep, fun _ => ⟨by rw [← heq]; exact hlt4, by rw [heq]⟩, fun h => absurd rfl h⟩
  · have hbf : (((mask >>> ch) &&& 1) == 1) = false := beq_false_of_ne hbit
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hv, fun _ _ => trivial, fun h => absurd h hbit, fun _ => ⟨trivial, trivial⟩⟩

theorem mapMask_spec (st : Nat × Nat × Nat × Nat × Nat) (hv : stValid st) (mask : Nat) :
    let res := mapMask st mask
    stValid res.1 ∧
    (∀ c : Fin 4, stGet st c < 4 → stGet res.1 c = stGet st c) ∧
    (∀ c : Fin 4, ((mask >>> c.val) &&& 1) = 1 → stGet res.1 c < 4) ∧
    (∀ (π : Equiv.Perm (Fin 4)),
      (∀ c : Fin 4, stGet res.1 c < 4 → (π c).val = stGet res.1 c) →
      res.2 = permMask π mask) := by
  dsimp only [mapMask]
  obtain ⟨hv0, hk0, hy0, hn0⟩ := mapMaskBit_spec st hv mask 0 0 (by decide)
  obtain ⟨hv1, hk1, hy1, hn1⟩ := mapMaskBit_spec (mapMaskBit st mask 0 0).1 hv0 mask 1 (mapMaskBit st mask 0 0).2 (by decide)
  obtain ⟨hv2, hk2, hy2, hn2⟩ := mapMaskBit_spec (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).1 hv1 mask 2 (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).2 (by decide)
  obtain ⟨hv3, hk3, hy3, hn3⟩ := mapMaskBit_spec (mapMaskBit (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).1 mask 2 (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).2).1 hv2 mask 3 (mapMaskBit (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).1 mask 2 (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).2).2 (by decide)
  set r0 := mapMaskBit st mask 0 0
  set r1 := mapMaskBit r0.1 mask 1 r0.2
  set r2 := mapMaskBit r1.1 mask 2 r1.2
  set r3 := mapMaskBit r2.1 mask 3 r2.2
  have hk_all : ∀ c : Fin 4, stGet st c < 4 → stGet r3.1 c = stGet st c := by
    intro c hc
    have h0 := hk0 c hc
    have h1 := hk1 c (by rw [h0]; exact hc)
    have h2 := hk2 c (by rw [h1, h0]; exact hc)
    have h3 := hk3 c (by rw [h2, h1, h0]; exact hc)
    omega
  have hmem : ∀ c : Fin 4, ((mask >>> c.val) &&& 1) = 1 → stGet r3.1 c < 4 := by
    intro c hc
    fin_cases c
    · change stGet r3.1 0 < 4
      obtain ⟨h0, _⟩ := hy0 hc
      change stGet r0.1 0 < 4 at h0
      have h1 := hk1 0 h0; have h2 := hk2 0 (by omega); have h3 := hk3 0 (by omega); omega
    · change stGet r3.1 1 < 4
      obtain ⟨h1, _⟩ := hy1 hc
      change stGet r1.1 1 < 4 at h1
      have h2 := hk2 1 h1; have h3 := hk3 1 (by omega); omega
    · change stGet r3.1 2 < 4
      obtain ⟨h2, _⟩ := hy2 hc
      change stGet r2.1 2 < 4 at h2
      have h3 := hk3 2 h2; omega
    · exact (hy3 hc).1
  refine ⟨hv3, hk_all, hmem, fun π hπ => ?_⟩
  have h0e : r0.2 = if ((mask >>> 0) &&& 1) == 1 then 1 <<< (π 0).val else 0 := by
    by_cases hb : ((mask >>> 0) &&& 1) = 1
    · obtain ⟨hlt, heq⟩ := hy0 hb
      change stGet r0.1 0 < 4 at hlt
      change r0.2 = (0 ||| (1 <<< stGet r0.1 0)) at heq
      have h1 := hk1 0 hlt; have h2 := hk2 0 (by omega); have h3 := hk3 0 (by omega)
      have hp := hπ 0 (by omega)
      simp only [hb, beq_self_eq_true, ↓reduceIte, heq, Nat.zero_or]
      congr 1; omega
    · have hbf : (((mask >>> 0) &&& 1) == 1) = false := beq_false_of_ne hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, (hn0 hb).2]
  have h1e : r1.2 = (r0.2 ||| if ((mask >>> 1) &&& 1) == 1 then 1 <<< (π 1).val else 0) := by
    by_cases hb : ((mask >>> 1) &&& 1) = 1
    · obtain ⟨hlt, heq⟩ := hy1 hb
      change stGet r1.1 1 < 4 at hlt
      change r1.2 = (r0.2 ||| (1 <<< stGet r1.1 1)) at heq
      have h2 := hk2 1 hlt; have h3 := hk3 1 (by omega)
      have hp := hπ 1 (by omega)
      simp only [hb, beq_self_eq_true, ↓reduceIte, heq]
      congr 2; omega
    · have hbf : (((mask >>> 1) &&& 1) == 1) = false := beq_false_of_ne hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, (hn1 hb).2, Nat.or_zero]
  have h2e : r2.2 = (r1.2 ||| if ((mask >>> 2) &&& 1) == 1 then 1 <<< (π 2).val else 0) := by
    by_cases hb : ((mask >>> 2) &&& 1) = 1
    · obtain ⟨hlt, heq⟩ := hy2 hb
      change stGet r2.1 2 < 4 at hlt
      change r2.2 = (r1.2 ||| (1 <<< stGet r2.1 2)) at heq
      have h3 := hk3 2 hlt
      have hp := hπ 2 (by omega)
      simp only [hb, beq_self_eq_true, ↓reduceIte, heq]
      congr 2; omega
    · have hbf : (((mask >>> 2) &&& 1) == 1) = false := beq_false_of_ne hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, (hn2 hb).2, Nat.or_zero]
  have h3e : r3.2 = (r2.2 ||| if ((mask >>> 3) &&& 1) == 1 then 1 <<< (π 3).val else 0) := by
    by_cases hb : ((mask >>> 3) &&& 1) = 1
    · obtain ⟨hlt, heq⟩ := hy3 hb
      change stGet r3.1 3 < 4 at hlt
      change r3.2 = (r2.2 ||| (1 <<< stGet r3.1 3)) at heq
      have hp := hπ 3 hlt
      simp only [hb, beq_self_eq_true, ↓reduceIte, heq]
      congr 2; omega
    · have hbf : (((mask >>> 3) &&& 1) == 1) = false := beq_false_of_ne hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, (hn3 hb).2, Nat.or_zero]
  rw [h3e, h2e, h1e, h0e]; rfl

def stRel (σ : Equiv.Perm (Fin 4)) (st1 st2 : Nat × Nat × Nat × Nat × Nat) : Prop :=
  st1.2.2.2.2 = st2.2.2.2.2 ∧ ∀ c : Fin 4, stGet st1 (σ c) = stGet st2 c

theorem mapAssign_stRel (σ : Equiv.Perm (Fin 4)) {st1 st2 : Nat × Nat × Nat × Nat × Nat}
    (hv1 : stValid st1) (hv2 : stValid st2) (hrel : stRel σ st1 st2) (ch : Nat) :
    stRel σ (mapAssign st1 (permLet σ ch)).1 (mapAssign st2 ch).1 ∧
    (mapAssign st1 (permLet σ ch)).2 = (mapAssign st2 ch).2 := by
  by_cases hc : ch < 4
  · let c0 : Fin 4 := ⟨ch, hc⟩
    change stRel σ (mapAssign st1 (permLet σ c0.val)).1 (mapAssign st2 c0.val).1 ∧
      (mapAssign st1 (permLet σ c0.val)).2 = (mapAssign st2 c0.val).2
    generalize c0 = c
    have hpc : permLet σ c.val = (σ c).val := by simp [permLet, c.isLt]
    rw [hpc]
    have hget := hrel.2 c
    by_cases hass : stGet st2 c < 4
    · have hass1 : stGet st1 (σ c) < 4 := by omega
      have hunch1 : (mapAssign st1 (σ c).val).1 = st1 ∧ (mapAssign st1 (σ c).val).2 = stGet st1 (σ c) := by
        rcases st1 with ⟨m0, m1, m2, m3, nxt⟩
        generalize hsc : (σ c) = d at hass1 ⊢
        fin_cases d <;> simp [mapAssign, stGet] at hass1 ⊢ <;> simp [hass1]
      have hunch2 : (mapAssign st2 c.val).1 = st2 ∧ (mapAssign st2 c.val).2 = stGet st2 c := by
        rcases st2 with ⟨m0, m1, m2, m3, nxt⟩
        fin_cases c <;> simp [mapAssign, stGet] at hass ⊢ <;> simp [hass]
      rw [hunch1.1, hunch1.2, hunch2.1, hunch2.2]
      exact ⟨hrel, hget⟩
    · have hun1 : ¬ stGet st1 (σ c) < 4 := by omega
      have hupd1 : (mapAssign st1 (σ c).val).1.2.2.2.2 = st1.2.2.2.2 + 1 ∧
          (mapAssign st1 (σ c).val).2 = st1.2.2.2.2 ∧
          ∀ d : Fin 4, stGet (mapAssign st1 (σ c).val).1 d = if d = σ c then st1.2.2.2.2 else stGet st1 d := by
        rcases st1 with ⟨m0, m1, m2, m3, nxt⟩
        generalize hsc : (σ c) = e at hun1 ⊢
        fin_cases e <;> simp only [mapAssign, stGet] at hun1 ⊢ <;> simp [hun1] <;>
          (intro d; fin_cases d <;> simp)
      have hupd2 : (mapAssign st2 c.val).1.2.2.2.2 = st2.2.2.2.2 + 1 ∧
          (mapAssign st2 c.val).2 = st2.2.2.2.2 ∧
          ∀ d : Fin 4, stGet (mapAssign st2 c.val).1 d = if d = c then st2.2.2.2.2 else stGet st2 d := by
        rcases st2 with ⟨m0, m1, m2, m3, nxt⟩
        fin_cases c <;> simp only [mapAssign, stGet] at hass ⊢ <;> simp [hass] <;>
          (intro d; fin_cases d <;> simp)
      refine ⟨⟨by rw [hupd1.1, hupd2.1, hrel.1], fun d => ?_⟩, by rw [hupd1.2.1, hupd2.2.1, hrel.1]⟩
      rw [hupd1.2.2 (σ d), hupd2.2.2 d]
      by_cases hdc : d = c
      · subst hdc; simp [hrel.1]
      · have hne : σ d ≠ σ c := fun h => hdc (σ.injective h)
        simp [hdc, hne, hrel.2 d]
  · have h4 : permLet σ ch = 4 := by simp [permLet, hc]
    rw [h4]
    have h1 := (mapAssign_spec st1 hv1 4).2.2.2 (by decide)
    have h2 := (mapAssign_spec st2 hv2 ch).2.2.2 hc
    rw [h1.1, h1.2, h2.1, h2.2]
    exact ⟨hrel, rfl⟩

def countUnass (st : Nat × Nat × Nat × Nat × Nat) (mask : Nat) : Nat :=
  (if ((mask >>> 0) &&& 1) == 1 && (stGet st 0 == 4) then 1 else 0) +
  (if ((mask >>> 1) &&& 1) == 1 && (stGet st 1 == 4) then 1 else 0) +
  (if ((mask >>> 2) &&& 1) == 1 && (stGet st 2 == 4) then 1 else 0) +
  (if ((mask >>> 3) &&& 1) == 1 && (stGet st 3 == 4) then 1 else 0)

theorem mapMask_bit_char (st : Nat × Nat × Nat × Nat × Nat) (hv : stValid st) (mask : Nat) :
    let res := mapMask st mask
    res.1.2.2.2.2 = st.2.2.2.2 + countUnass st mask ∧
    (∀ c : Fin 4, (stGet res.1 c < 4) ↔ (stGet st c < 4 ∨ ((mask >>> c.val) &&& 1) = 1)) ∧
    (∀ j : Nat, j < 4 →
      (((res.2 >>> j) &&& 1) = 1 ↔
        ((∃ c : Fin 4, stGet st c = j ∧ ((mask >>> c.val) &&& 1) = 1) ∨
         (st.2.2.2.2 ≤ j ∧ j < st.2.2.2.2 + countUnass st mask)))) := by
  have hstep : ∀ (s : Nat × Nat × Nat × Nat × Nat) (hs : stValid s) (ch acc : Nat) (hch : ch < 4),
      let r := mapMaskBit s mask ch acc
      let add1 := if ((mask >>> ch) &&& 1) == 1 && (stGet s ⟨ch, hch⟩ == 4) then 1 else 0
      r.1.2.2.2.2 = s.2.2.2.2 + add1 ∧
      (∀ c : Fin 4, stGet r.1 c < 4 ↔ (stGet s c < 4 ∨ (c.val = ch ∧ ((mask >>> ch) &&& 1) = 1))) ∧
      (∀ j : Nat, j < 4 →
        (((r.2 >>> j) &&& 1) = 1 ↔
          (((acc >>> j) &&& 1) = 1 ∨
           (((mask >>> ch) &&& 1) = 1 ∧
            ((stGet s ⟨ch, hch⟩ = j) ∨ (stGet s ⟨ch, hch⟩ = 4 ∧ j = s.2.2.2.2)))))) := by
    intro s hs ch acc hch
    dsimp only [mapMaskBit]
    by_cases hb : ((mask >>> ch) &&& 1) = 1
    · simp only [hb, beq_self_eq_true, Bool.true_and, ↓reduceIte]
      by_cases hass : stGet s ⟨ch, hch⟩ < 4
      · have hne4 : (stGet s ⟨ch, hch⟩ == 4) = false := by simp; omega
        have hunch : (mapAssign s ch).1 = s ∧ (mapAssign s ch).2 = stGet s ⟨ch, hch⟩ := by
          rcases s with ⟨m0, m1, m2, m3, nxt⟩
          interval_cases ch <;> simp [mapAssign, stGet] at hass ⊢ <;> simp [hass]
        rw [hunch.1, hunch.2, hne4]
        refine ⟨by simp, fun c => ⟨Or.inl, fun h => h.elim id (fun ⟨hc, _⟩ => by
            have : c = ⟨ch, hch⟩ := Fin.ext hc; rwa [this])⟩, fun j hj => ?_⟩
        rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
        have hbit1 : (((1 <<< stGet s ⟨ch, hch⟩) >>> j) &&& 1) = if stGet s ⟨ch, hch⟩ = j then 1 else 0 := by
          generalize hidx : stGet s ⟨ch, hch⟩ = idx at hass ⊢
          interval_cases idx <;> interval_cases j <;> decide
        rw [hbit1]
        have ha := and_one_eq_zero_or_one (acc >>> j)
        rcases ha with ha | ha
        · by_cases he : stGet s ⟨ch, hch⟩ = j
          · simp [ha, he]
          · simp [ha, he]; omega
        · by_cases he : stGet s ⟨ch, hch⟩ = j <;> simp [ha, he]
      · have heq4 : stGet s ⟨ch, hch⟩ = 4 := by
          have hs1 := hs.1
          rcases hs.2.1 ⟨ch, hch⟩ with h | h <;> omega
        have hbe4 : (stGet s ⟨ch, hch⟩ == 4) = true := by simp [heq4]
        have hnxt4 : s.2.2.2.2 < 4 := by
          have hspec := (mapAssign_spec s hs ch).2.2.1 hch
          rcases s with ⟨m0, m1, m2, m3, nxt⟩
          interval_cases ch <;> simp only [mapAssign, stGet] at hass hspec ⊢ <;> simp [hass] at hspec <;> exact hspec
        have hupd : (mapAssign s ch).1.2.2.2.2 = s.2.2.2.2 + 1 ∧
            (mapAssign s ch).2 = s.2.2.2.2 ∧
            ∀ d : Fin 4, stGet (mapAssign s ch).1 d = if d = ⟨ch, hch⟩ then s.2.2.2.2 else stGet s d := by
          rcases s with ⟨m0, m1, m2, m3, nxt⟩
          interval_cases ch <;> simp only [mapAssign, stGet] at hass ⊢ <;> simp [hass] <;>
            (intro d; fin_cases d <;> simp)
        rw [hupd.1, hupd.2.1, hbe4]
        refine ⟨by simp, fun c => ?_, fun j hj => ?_⟩
        · rw [hupd.2.2 c]
          by_cases hc : c = ⟨ch, hch⟩
          · subst hc; simp [hnxt4]
          · have hne : c.val ≠ ch := fun h => hc (Fin.ext h)
            simp [hc, hne]
        · rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
          have hbit1 : (((1 <<< s.2.2.2.2) >>> j) &&& 1) = if s.2.2.2.2 = j then 1 else 0 := by
            generalize hidx : s.2.2.2.2 = idx at hnxt4 ⊢
            interval_cases idx <;> interval_cases j <;> decide
          rw [hbit1]
          have ha := and_one_eq_zero_or_one (acc >>> j)
          rcases ha with ha | ha
          · by_cases he : s.2.2.2.2 = j
            · simp [ha, he, heq4]
            · simp [ha, he, heq4]; omega
          · by_cases he : s.2.2.2.2 = j <;> simp [ha, he, heq4]
    · have hbf : (((mask >>> ch) &&& 1) == 1) = false := beq_false_of_ne hb
      simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨trivial, fun c => ⟨Or.inl, fun h => h.elim id (fun ⟨_, h1⟩ => absurd h1 hb)⟩,
        fun j _ => ⟨Or.inl, fun h => h.elim id (fun ⟨h1, _⟩ => absurd h1 hb)⟩⟩
  dsimp only [mapMask, countUnass]
  obtain ⟨hv0, hk0, _, _⟩ := mapMaskBit_spec st hv mask 0 0 (by decide)
  obtain ⟨hv1, hk1, _, _⟩ := mapMaskBit_spec (mapMaskBit st mask 0 0).1 hv0 mask 1 (mapMaskBit st mask 0 0).2 (by decide)
  obtain ⟨hv2, hk2, _, _⟩ := mapMaskBit_spec (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).1 hv1 mask 2 (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).2 (by decide)
  obtain ⟨hn0, ha0, hb0⟩ := hstep st hv 0 0 (by decide)
  obtain ⟨hn1, ha1, hb1⟩ := hstep (mapMaskBit st mask 0 0).1 hv0 1 (mapMaskBit st mask 0 0).2 (by decide)
  obtain ⟨hn2, ha2, hb2⟩ := hstep (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).1 hv1 2 (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).2 (by decide)
  obtain ⟨hn3, ha3, hb3⟩ := hstep (mapMaskBit (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).1 mask 2 (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).2).1 hv2 3 (mapMaskBit (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).1 mask 2 (mapMaskBit (mapMaskBit st mask 0 0).1 mask 1 (mapMaskBit st mask 0 0).2).2).2 (by decide)
  set r0 := mapMaskBit st mask 0 0
  set r1 := mapMaskBit r0.1 mask 1 r0.2
  set r2 := mapMaskBit r1.1 mask 2 r1.2
  set r3 := mapMaskBit r2.1 mask 3 r2.2
  have hg1_0 : stGet r0.1 ⟨1, by decide⟩ = stGet st 1 := by
    change stGet r0.1 1 = stGet st 1
    by_cases h : stGet st 1 < 4
    · exact hk0 1 h
    · have hv_1 := hv.1; have hv0_1 := hv0.1
      have h4 : stGet st 1 = 4 := by rcases hv.2.1 1 with x | x <;> omega
      have h4' : ¬ stGet r0.1 1 < 4 := by rw [ha0 1]; simp [h]
      rcases hv0.2.1 1 with x | x <;> omega
  have hg2_1 : stGet r1.1 ⟨2, by decide⟩ = stGet st 2 := by
    change stGet r1.1 2 = stGet st 2
    by_cases h : stGet st 2 < 4
    · rw [hk1 2 (by rw [hk0 2 h]; exact h), hk0 2 h]
    · have hv_1 := hv.1; have hv1_1 := hv1.1
      have h4 : stGet st 2 = 4 := by rcases hv.2.1 2 with x | x <;> omega
      have h4' : ¬ stGet r1.1 2 < 4 := by rw [ha1 2, ha0 2]; simp [h]
      rcases hv1.2.1 2 with x | x <;> omega
  have hg3_2 : stGet r2.1 ⟨3, by decide⟩ = stGet st 3 := by
    change stGet r2.1 3 = stGet st 3
    by_cases h : stGet st 3 < 4
    · rw [hk2 3 (by rw [hk1 3 (by rw [hk0 3 h]; exact h), hk0 3 h]; exact h),
          hk1 3 (by rw [hk0 3 h]; exact h), hk0 3 h]
    · have hv_1 := hv.1; have hv2_1 := hv2.1
      have h4 : stGet st 3 = 4 := by rcases hv.2.1 3 with x | x <;> omega
      have h4' : ¬ stGet r2.1 3 < 4 := by rw [ha2 3, ha1 3, ha0 3]; simp [h]
      rcases hv2.2.1 3 with x | x <;> omega
  have hg0_eq : stGet st ⟨0, by decide⟩ = stGet st 0 := rfl
  rw [hg0_eq] at hn0 hb0
  rw [hg1_0] at hn1 hb1
  rw [hg2_1] at hn2 hb2
  rw [hg3_2] at hn3 hb3
  refine ⟨by rw [hn3, hn2, hn1, hn0]; omega, fun c => ?_, fun j hj => ?_⟩
  · rw [ha3 c, ha2 c, ha1 c, ha0 c]
    fin_cases c <;> simp
  · rw [hb3 j hj, hb2 j hj, hb1 j hj, hb0 j hj]
    have hzero : ((0 >>> j) &&& 1) ≠ 1 := by simp
    simp only [hzero, false_or]
    constructor
    · intro h
      rcases h with (((⟨h0, h0'⟩ | ⟨h1, h1'⟩) | ⟨h2, h2'⟩) | ⟨h3, h3'⟩)
      · rcases h0' with heq | ⟨heq4, hj0⟩
        · exact Or.inl ⟨0, heq, h0⟩
        · right; simp only [h0, heq4, beq_self_eq_true, Bool.and_self, ↓reduceIte] at *; omega
      · rcases h1' with heq | ⟨heq4, hj1⟩
        · exact Or.inl ⟨1, heq, h1⟩
        · right; simp only [h1, heq4, beq_self_eq_true, Bool.and_self, ↓reduceIte] at *; omega
      · rcases h2' with heq | ⟨heq4, hj2⟩
        · exact Or.inl ⟨2, heq, h2⟩
        · right; simp only [h2, heq4, beq_self_eq_true, Bool.and_self, ↓reduceIte] at *; omega
      · rcases h3' with heq | ⟨heq4, hj3⟩
        · exact Or.inl ⟨3, heq, h3⟩
        · right; simp only [h3, heq4, beq_self_eq_true, Bool.and_self, ↓reduceIte] at *; omega
    · rintro (⟨c, hcj, hcm⟩ | ⟨hlo, hhi⟩)
      · fin_cases c
        · left; left; left; exact ⟨hcm, Or.inl hcj⟩
        · left; left; right; exact ⟨hcm, Or.inl hcj⟩
        · left; right; exact ⟨hcm, Or.inl hcj⟩
        · right; exact ⟨hcm, Or.inl hcj⟩
      ·
        set a0 := if ((mask >>> 0) &&& 1) == 1 && (stGet st 0 == 4) then 1 else 0
        set a1 := if ((mask >>> 1) &&& 1) == 1 && (stGet st 1 == 4) then 1 else 0
        set a2 := if ((mask >>> 2) &&& 1) == 1 && (stGet st 2 == 4) then 1 else 0
        set a3 := if ((mask >>> 3) &&& 1) == 1 && (stGet st 3 == 4) then 1 else 0
        by_cases h0 : j < st.2.2.2.2 + a0
        · have ha01 : a0 = 1 := by dsimp only [a0] at h0 ⊢; split_ifs at h0 ⊢ <;> omega
          have hp0 : ((mask >>> 0) &&& 1) = 1 ∧ stGet st 0 = 4 := by
            dsimp only [a0] at ha01; split_ifs at ha01 with h
            simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
          left; left; left; exact ⟨hp0.1, Or.inr ⟨hp0.2, by omega⟩⟩
        · by_cases h1 : j < st.2.2.2.2 + a0 + a1
          · have ha11 : a1 = 1 := by dsimp only [a1] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
            have hp1 : ((mask >>> 1) &&& 1) = 1 ∧ stGet st 1 = 4 := by
              dsimp only [a1] at ha11; split_ifs at ha11 with h
              simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
            left; left; right; exact ⟨hp1.1, Or.inr ⟨hp1.2, by omega⟩⟩
          · by_cases h2 : j < st.2.2.2.2 + a0 + a1 + a2
            · have ha21 : a2 = 1 := by dsimp only [a2] at h2 ⊢; split_ifs at h2 ⊢ <;> omega
              have hp2 : ((mask >>> 2) &&& 1) = 1 ∧ stGet st 2 = 4 := by
                dsimp only [a2] at ha21; split_ifs at ha21 with h
                simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
              left; right; exact ⟨hp2.1, Or.inr ⟨hp2.2, by omega⟩⟩
            · have ha31 : a3 = 1 := by dsimp only [a3] at hhi ⊢; split_ifs at hhi ⊢ <;> omega
              have hp3 : ((mask >>> 3) &&& 1) = 1 ∧ stGet st 3 = 4 := by
                dsimp only [a3] at ha31; split_ifs at ha31 with h
                simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
              right; exact ⟨hp3.1, Or.inr ⟨hp3.2, by omega⟩⟩

theorem countUnass_stRel (σ : Equiv.Perm (Fin 4)) {st1 st2 : Nat × Nat × Nat × Nat × Nat}
    (hrel : stRel σ st1 st2) (mask : Nat) :
    countUnass st1 (permMask σ mask) = countUnass st2 mask := by
  have hsum : ∀ (f : Fin 4 → Nat),
      f 0 + f 1 + f 2 + f 3 = ∑ c : Fin 4, f c := by
    intro f; simp [Fin.sum_univ_four, add_assoc]
  unfold countUnass
  let f1 : Fin 4 → Nat := fun c => if ((permMask σ mask >>> c.val) &&& 1) == 1 && (stGet st1 c == 4) then 1 else 0
  let f2 : Fin 4 → Nat := fun c => if ((mask >>> c.val) &&& 1) == 1 && (stGet st2 c == 4) then 1 else 0
  change f1 0 + f1 1 + f1 2 + f1 3 = f2 0 + f2 1 + f2 2 + f2 3
  rw [hsum f1, hsum f2]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  dsimp only [f1, f2]
  rw [permMask_bit, hrel.2 c]

theorem mapMask_pair_stRel (σ : Equiv.Perm (Fin 4)) {st1 st2 : Nat × Nat × Nat × Nat × Nat}
    (hv1 : stValid st1) (hv2 : stValid st2) (hrel : stRel σ st1 st2)
    (nv nu : Nat) (hsub : nu = 0 ∨ ∀ c : Fin 4, ((nv >>> c.val) &&& 1) = 1 → ((nu >>> c.val) &&& 1) = 1) :
    (mapMask st1 (permMask σ nv)).2 = (mapMask st2 nv).2 ∧
    (mapMask (mapMask st1 (permMask σ nv)).1 (permMask σ nu)).2 =
      (mapMask (mapMask st2 nv).1 nu).2 := by
  have hlt16 : ∀ st m, stValid st → (mapMask st m).2 < 16 := by
    intro st m hs
    have hms := mapMask_spec st hs m
    rw [hms.2.2.2 (stToPerm _ hms.1) (fun c hc => stToPerm_apply_of_assigned _ hms.1 c hc)]
    exact permMask_lt16 _ _
  have hc1 := mapMask_bit_char st1 hv1 (permMask σ nv)
  have hc2 := mapMask_bit_char st2 hv2 nv
  have hcu := countUnass_stRel σ hrel nv
  have hvm_eq : (mapMask st1 (permMask σ nv)).2 = (mapMask st2 nv).2 := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < 4
    · rw [testBit_eq_shr_and, testBit_eq_shr_and, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, hc1.2.2 j hj, hc2.2.2 j hj, hrel.1, hcu]
      constructor
      · rintro (⟨d, hdj, hdm⟩ | hrange)
        · left; refine ⟨σ.symm d, ?_, ?_⟩
          · rw [← hrel.2 (σ.symm d), Equiv.apply_symm_apply]; exact hdj
          · rw [← permMask_bit σ nv (σ.symm d), Equiv.apply_symm_apply]; exact hdm
        · exact Or.inr hrange
      · rintro (⟨c, hcj, hcm⟩ | hrange)
        · left; refine ⟨σ c, ?_, ?_⟩
          · rw [hrel.2 c]; exact hcj
          · rw [permMask_bit]; exact hcm
        · exact Or.inr hrange
    · rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt16 (hlt16 _ _ hv1) hj),
          Nat.testBit_lt_two_pow (lt_two_pow_of_lt16 (hlt16 _ _ hv2) hj)]
  refine ⟨hvm_eq, ?_⟩
  rcases hsub with rfl | hsub
  · rw [permMask_zero]
    have h0 : ∀ s, (mapMask s 0).2 = 0 := fun s => by simp [mapMask, mapMaskBit]
    rw [h0, h0]
  · set st1' := (mapMask st1 (permMask σ nv)).1
    set st2' := (mapMask st2 nv).1
    have hv1' : stValid st1' := (mapMask_spec st1 hv1 (permMask σ nv)).1
    have hv2' : stValid st2' := (mapMask_spec st2 hv2 nv).1
    have hk1' : ∀ c : Fin 4, stGet st1 c < 4 → stGet st1' c = stGet st1 c :=
      (mapMask_spec st1 hv1 (permMask σ nv)).2.1
    have hk2' : ∀ c : Fin 4, stGet st2 c < 4 → stGet st2' c = stGet st2 c :=
      (mapMask_spec st2 hv2 nv).2.1
    have hc1_lt : ∀ c : Fin 4, (stGet st1' c < 4) ↔ (stGet st1 c < 4 ∨ ((permMask σ nv >>> c.val) &&& 1) = 1) :=
      hc1.2.1
    have hc2_lt : ∀ c : Fin 4, (stGet st2' c < 4) ↔ (stGet st2 c < 4 ∨ ((nv >>> c.val) &&& 1) = 1) :=
      hc2.2.1
    have hv1_1 := hv1.1; have hv2_1 := hv2.1; have hv1'_1 := hv1'.1; have hv2'_1 := hv2'.1; have hrel1 := hrel.1
    have hcu2 : countUnass st1' (permMask σ nu) = countUnass st2' nu := by
      have hsum : ∀ (f : Fin 4 → Nat), f 0 + f 1 + f 2 + f 3 = ∑ c : Fin 4, f c := fun f => by
        simp [Fin.sum_univ_four, add_assoc]
      unfold countUnass
      let f1 : Fin 4 → Nat := fun c => if ((permMask σ nu >>> c.val) &&& 1) == 1 && (stGet st1' c == 4) then 1 else 0
      let f2 : Fin 4 → Nat := fun c => if ((nu >>> c.val) &&& 1) == 1 && (stGet st2' c == 4) then 1 else 0
      change f1 0 + f1 1 + f1 2 + f1 3 = f2 0 + f2 1 + f2 2 + f2 3
      rw [hsum f1, hsum f2, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      dsimp only [f1, f2]
      rw [permMask_bit]
      have h4iff : stGet st1' (σ c) = 4 ↔ stGet st2' c = 4 := by
        have h1 : stGet st1' (σ c) = 4 ↔ ¬ stGet st1' (σ c) < 4 := by
          rcases hv1'.2.1 (σ c) with x | x <;> omega
        have h2 : stGet st2' c = 4 ↔ ¬ stGet st2' c < 4 := by
          rcases hv2'.2.1 c with x | x <;> omega
        rw [h1, h2, hc1_lt (σ c), hc2_lt c, hrel.2 c, permMask_bit]
      by_cases he : stGet st2' c = 4
      · simp [he, h4iff.mpr he]
      · have he1 : stGet st1' (σ c) ≠ 4 := fun h => he (h4iff.mp h)
        simp [he, he1]
    have hcu1' := mapMask_bit_char st1' hv1' (permMask σ nu)
    have hcu2' := mapMask_bit_char st2' hv2' nu
    have hnxt_eq : st1'.2.2.2.2 = st2'.2.2.2.2 := by rw [hc1.1, hc2.1, hrel.1, hcu]
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < 4
    · rw [testBit_eq_shr_and, testBit_eq_shr_and, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, hcu1'.2.2 j hj, hcu2'.2.2 j hj, hnxt_eq, hcu2]
      have hpre :
          (∃ d : Fin 4, stGet st1' d = j ∧ ((permMask σ nu >>> d.val) &&& 1) = 1) ↔
          (∃ c : Fin 4, stGet st2' c = j ∧ ((nu >>> c.val) &&& 1) = 1) := by
        by_cases hj_old : j < st1.2.2.2.2
        · constructor
          · rintro ⟨d, hdj, hdm⟩
            have hwas : stGet st1 d < 4 := by
              by_contra hnot
              have h4 : stGet st1 d = 4 := by rcases hv1.2.1 d with x | x <;> omega
              obtain ⟨c0, hc0⟩ := hv1.2.2.2 j hj_old
              have hc0' := hk1' c0 (by omega)
              have : d = c0 := hv1'.2.2.1 d c0 (by omega) (by omega)
              subst this; omega
            have hold : stGet st1 d = j := by have := hk1' d hwas; omega
            refine ⟨σ.symm d, ?_, ?_⟩
            · have h2was : stGet st2 (σ.symm d) = j := by rw [← hrel.2 (σ.symm d), Equiv.apply_symm_apply]; exact hold
              rw [hk2' (σ.symm d) (by omega)]; exact h2was
            · rw [← permMask_bit σ nu (σ.symm d), Equiv.apply_symm_apply]; exact hdm
          · rintro ⟨c, hcj, hcm⟩
            have hwas : stGet st2 c < 4 := by
              by_contra hnot
              have h4 : stGet st2 c = 4 := by rcases hv2.2.1 c with x | x <;> omega
              obtain ⟨c0, hc0⟩ := hv2.2.2.2 j (by omega)
              have hc0' := hk2' c0 (by omega)
              have : c = c0 := hv2'.2.2.1 c c0 (by omega) (by omega)
              subst this; omega
            have hold : stGet st2 c = j := by have := hk2' c hwas; omega
            refine ⟨σ c, ?_, ?_⟩
            · have h1was : stGet st1 (σ c) = j := by rw [hrel.2 c]; exact hold
              rw [hk1' (σ c) (by omega)]; exact h1was
            · rw [permMask_bit]; exact hcm
        · by_cases hj_mid : j < st1'.2.2.2.2
          ·
            have hL : ∃ d : Fin 4, stGet st1' d = j ∧ ((permMask σ nu >>> d.val) &&& 1) = 1 := by
              obtain ⟨d, hdj⟩ := hv1'.2.2.2 j hj_mid
              have hnot_old : ¬ stGet st1 d < 4 := by
                intro hlt; have := hk1' d hlt
                rcases hv1.2.1 d with x | x <;> omega
              have hnv : ((permMask σ nv >>> d.val) &&& 1) = 1 := by
                have h := (hc1_lt d).mp (by omega); exact h.resolve_left hnot_old
              have hnv' : ((nv >>> (σ.symm d).val) &&& 1) = 1 := by
                rwa [← permMask_bit σ nv (σ.symm d), Equiv.apply_symm_apply]
              have hnu' := hsub (σ.symm d) hnv'
              refine ⟨d, hdj, ?_⟩
              have hpm := permMask_bit σ nu (σ.symm d)
              rw [Equiv.apply_symm_apply] at hpm
              exact hpm.trans hnu'
            have hR : ∃ c : Fin 4, stGet st2' c = j ∧ ((nu >>> c.val) &&& 1) = 1 := by
              obtain ⟨c, hcj⟩ := hv2'.2.2.2 j (by omega)
              have hnot_old : ¬ stGet st2 c < 4 := by
                intro hlt; have := hk2' c hlt
                rcases hv2.2.1 c with x | x <;> omega
              have hnv : ((nv >>> c.val) &&& 1) = 1 := by
                have h := (hc2_lt c).mp (by omega); exact h.resolve_left hnot_old
              exact ⟨c, hcj, hsub c hnv⟩
            exact ⟨fun _ => hR, fun _ => hL⟩
          ·
            have hL : ¬ ∃ d : Fin 4, stGet st1' d = j ∧ ((permMask σ nu >>> d.val) &&& 1) = 1 := by
              rintro ⟨d, hdj, _⟩; rcases hv1'.2.1 d with x | x <;> omega
            have hR : ¬ ∃ c : Fin 4, stGet st2' c = j ∧ ((nu >>> c.val) &&& 1) = 1 := by
              rintro ⟨c, hcj, _⟩; rcases hv2'.2.1 c with x | x <;> omega
            exact ⟨fun h => absurd h hL, fun h => absurd h hR⟩
      exact or_congr_left hpre
    · rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt16 (hlt16 _ _ hv1') hj),
          Nat.testBit_lt_two_pow (lt_two_pow_of_lt16 (hlt16 _ _ hv2') hj)]

private lemma packCanon_perm_inv (σ : Equiv.Perm (Fin 4))
    (xd0 xd1 xd2 xd3 yd0 yd1 yd2 a0 a1 a2 a3 b0 b1 b2 nv nu : Nat)
    (hsub : nu = 0 ∨ ∀ c : Fin 4, ((nv >>> c.val) &&& 1) = 1 → ((nu >>> c.val) &&& 1) = 1) :
    (let r1 := mapAssign (4, 4, 4, 4, 0) (permLet σ a0)
     let r2 := mapAssign r1.1 (permLet σ a1)
     let r3 := mapAssign r2.1 (permLet σ a2)
     let r4 := mapAssign r3.1 (permLet σ a3)
     let r5 := mapAssign r4.1 (permLet σ b0)
     let r6 := mapAssign r5.1 (permLet σ b1)
     let r7 := mapAssign r6.1 (permLet σ b2)
     let r8 := mapMask r7.1 (permMask σ nv)
     let r9 := mapMask r8.1 (permMask σ nu)
     packState xd0 xd1 xd2 xd3 r1.2 r2.2 r3.2 r4.2 yd0 yd1 yd2 r5.2 r6.2 r7.2 r8.2 r9.2) =
    (let r1 := mapAssign (4, 4, 4, 4, 0) a0
     let r2 := mapAssign r1.1 a1
     let r3 := mapAssign r2.1 a2
     let r4 := mapAssign r3.1 a3
     let r5 := mapAssign r4.1 b0
     let r6 := mapAssign r5.1 b1
     let r7 := mapAssign r6.1 b2
     let r8 := mapMask r7.1 nv
     let r9 := mapMask r8.1 nu
     packState xd0 xd1 xd2 xd3 r1.2 r2.2 r3.2 r4.2 yd0 yd1 yd2 r5.2 r6.2 r7.2 r8.2 r9.2) := by
  dsimp only
  have h4get : ∀ d : Fin 4, stGet (4, 4, 4, 4, 0) d = 4 := fun d => by fin_cases d <;> rfl
  have hr0 : stRel σ (4, 4, 4, 4, 0) (4, 4, 4, 4, 0) := ⟨rfl, fun c => by rw [h4get, h4get]⟩
  have hv0 := stValid_init
  obtain ⟨hr1, he1⟩ := mapAssign_stRel σ hv0 hv0 hr0 a0
  have hv1a := (mapAssign_spec _ hv0 (permLet σ a0)).1; have hv1b := (mapAssign_spec _ hv0 a0).1
  obtain ⟨hr2, he2⟩ := mapAssign_stRel σ hv1a hv1b hr1 a1
  have hv2a := (mapAssign_spec _ hv1a (permLet σ a1)).1; have hv2b := (mapAssign_spec _ hv1b a1).1
  obtain ⟨hr3, he3⟩ := mapAssign_stRel σ hv2a hv2b hr2 a2
  have hv3a := (mapAssign_spec _ hv2a (permLet σ a2)).1; have hv3b := (mapAssign_spec _ hv2b a2).1
  obtain ⟨hr4, he4⟩ := mapAssign_stRel σ hv3a hv3b hr3 a3
  have hv4a := (mapAssign_spec _ hv3a (permLet σ a3)).1; have hv4b := (mapAssign_spec _ hv3b a3).1
  obtain ⟨hr5, he5⟩ := mapAssign_stRel σ hv4a hv4b hr4 b0
  have hv5a := (mapAssign_spec _ hv4a (permLet σ b0)).1; have hv5b := (mapAssign_spec _ hv4b b0).1
  obtain ⟨hr6, he6⟩ := mapAssign_stRel σ hv5a hv5b hr5 b1
  have hv6a := (mapAssign_spec _ hv5a (permLet σ b1)).1; have hv6b := (mapAssign_spec _ hv5b b1).1
  obtain ⟨hr7, he7⟩ := mapAssign_stRel σ hv6a hv6b hr6 b2
  have hv7a := (mapAssign_spec _ hv6a (permLet σ b2)).1; have hv7b := (mapAssign_spec _ hv6b b2).1
  obtain ⟨hm1, hm2⟩ := mapMask_pair_stRel σ hv7a hv7b hr7 nv nu hsub
  rw [he1, he2, he3, he4, he5, he6, he7, hm1, hm2]

theorem closeAndCanon_perm_inv (σ : Equiv.Perm (Fin 4))
    (ax0 ax1 ax2 ax3 ax4 xl0 xl1 xl2 xl3 ay0 ay1 ay2 ay3 yl0 yl1 yl2 vm um : Nat)
    (_hvm : vm < 16) (hum : um < 16) :
    closeAndCanon ax0 ax1 ax2 ax3 ax4
      (permLet σ xl0) (permLet σ xl1) (permLet σ xl2) (permLet σ xl3)
      ay0 ay1 ay2 ay3 (permLet σ yl0) (permLet σ yl1) (permLet σ yl2)
      (permMask σ vm) (permMask σ um) =
    closeAndCanon ax0 ax1 ax2 ax3 ax4 xl0 xl1 xl2 xl3 ay0 ay1 ay2 ay3 yl0 yl1 yl2 vm um := by
  unfold closeAndCanon
  dsimp only
  set ax0' := if (ax0 == ax1 && ax2 == ax1 + 1) = true then ax1 - 1 else ax0
  set eb3 := extBlocked3 ay0 ay1 ay2 ay3 yl0 yl1 yl2
  set eb4 := extBlocked4 ax0' ax1 ax2 ax3 ax4 xl0 xl1 xl2 xl3
  rw [extBlocked3_perm, extBlocked4_perm]
  change (let nv := permMask σ vm ||| permMask σ eb3
    let nu := if (permMask σ um != 0) = true then permMask σ um ||| permMask σ eb4 ||| nv else 0
    if ((nv ||| nu ||| permMask σ eb4) &&& 15 == 15) = true then 0 else _) =
    (let nv := vm ||| eb3
    let nu := if (um != 0) = true then um ||| eb4 ||| nv else 0
    if ((nv ||| nu ||| eb4) &&& 15 == 15) = true then 0 else _)
  dsimp only
  have hum_iff : (permMask σ um != 0) = (um != 0) := by
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, permMask_eq_zero_iff σ hum]
  rw [hum_iff, ← permMask_or]
  set nv := vm ||| eb3
  have hnu_eq :
      (if (um != 0) = true then permMask σ um ||| permMask σ eb4 ||| permMask σ nv else 0) =
      permMask σ (if (um != 0) = true then um ||| eb4 ||| nv else 0) := by
    by_cases h : (um != 0) = true
    · rw [ite_eq_left h, ite_eq_left h, ← permMask_or, ← permMask_or]
    · rw [ite_eq_right h, ite_eq_right h]; exact (permMask_zero σ).symm
  rw [hnu_eq]
  set nu := if (um != 0) = true then um ||| eb4 ||| nv else 0
  rw [← permMask_or, ← permMask_or]
  have h15 : ∀ m : Nat, (((permMask σ m) &&& 15) == 15) = ((m &&& 15) == 15) := by
    intro m; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, permMask_eq_15_iff]
  rw [h15]
  by_cases hdead : (((nv ||| nu ||| eb4) &&& 15) == 15) = true
  · rw [ite_eq_left hdead, ite_eq_left hdead]
  · rw [ite_eq_right hdead, ite_eq_right hdead]
    have h4p : ∀ (b : Bool) (x : Nat), (if b = true then 4 else permLet σ x) = permLet σ (if b = true then 4 else x) := by
      intro b x; cases b <;> simp [permLet_four]
    rw [h4p, h4p, h4p]
    have hsub : nu = 0 ∨ ∀ c : Fin 4, ((nv >>> c.val) &&& 1) = 1 → ((nu >>> c.val) &&& 1) = 1 := by
      dsimp only [nu]
      by_cases hu : (um != 0) = true
      · rw [ite_eq_left hu]; right; intro c hc
        rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, hc]
        have := and_one_eq_zero_or_one ((um ||| eb4) >>> c.val)
        rcases this with h | h <;> simp [h]
      · rw [ite_eq_right hu]; left; rfl
    exact packCanon_perm_inv σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nv nu hsub

end Chvatal31b
