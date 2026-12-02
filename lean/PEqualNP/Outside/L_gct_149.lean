import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_149

lemma digitSum_add_divSum (n : ℕ) :
    (Nat.digits 2 n).sum + ∑ i ∈ Finset.range (Nat.log 2 n).succ, n / 2 ^ i.succ = n := by
  have h := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := 2) n
  rw [show (2 - 1) = 1 by decide, one_mul] at h
  have hs : (Nat.digits 2 n).sum ≤ n := Nat.digit_sum_le 2 n
  calc
    (Nat.digits 2 n).sum + ∑ i ∈ Finset.range (Nat.log 2 n).succ, n / 2 ^ i.succ
        = (Nat.digits 2 n).sum + (n - (Nat.digits 2 n).sum) := by rw [h]
    _ = n := Nat.add_sub_cancel' hs

lemma divSum_extend (n M : ℕ) (hM : (Nat.log 2 n).succ ≤ M) :
    ∑ i ∈ Finset.range M, n / 2 ^ i.succ =
      ∑ i ∈ Finset.range (Nat.log 2 n).succ, n / 2 ^ i.succ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hM
  rw [hk, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range k, n / 2 ^ ((Nat.log 2 n).succ + i).succ = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i _
    refine Nat.div_eq_of_lt ?_
    refine lt_of_lt_of_le (Nat.lt_pow_succ_log_self (b := 2) (by decide) n) ?_
    refine Nat.pow_le_pow_right (by decide : 0 < 2) ?_
    exact Nat.le_succ_of_le (Nat.le_add_right _ _)
  rw [hzero, add_zero]

lemma digitSum_repr (n N : ℕ) (hN : (Nat.log 2 n).succ ≤ N) :
    (Nat.digits 2 n).sum = n - ∑ i ∈ Finset.range N, n / 2 ^ i.succ := by
  have h := digitSum_add_divSum n
  rw [← divSum_extend n N hN] at h
  exact Nat.eq_sub_of_add_eq h

lemma digitSum_add (a b : ℕ) :
    (Nat.digits 2 (a + b)).sum ≤ (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  let N := (Nat.log 2 (a + b)).succ
  have hNa : (Nat.log 2 a).succ ≤ N := Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right _ _))
  have hNb : (Nat.log 2 b).succ ≤ N := Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_left _ _))
  have hSa : ∑ i ∈ Finset.range N, a / 2 ^ i.succ ≤ a := by
    have h := digitSum_add_divSum a
    rw [← divSum_extend a N hNa] at h
    exact Nat.le_trans (Nat.le_add_left _ _) (le_of_eq h)
  have hSb : ∑ i ∈ Finset.range N, b / 2 ^ i.succ ≤ b := by
    have h := digitSum_add_divSum b
    rw [← divSum_extend b N hNb] at h
    exact Nat.le_trans (Nat.le_add_left _ _) (le_of_eq h)
  have hgrow : ∑ i ∈ Finset.range N, a / 2 ^ i.succ + ∑ i ∈ Finset.range N, b / 2 ^ i.succ
      ≤ ∑ i ∈ Finset.range N, (a + b) / 2 ^ i.succ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro i _
    exact Nat.div_add_div_le_add_div (x := a) (y := b) (z := 2 ^ i.succ)
  calc
    (Nat.digits 2 (a + b)).sum
        = (a + b) - ∑ i ∈ Finset.range N, (a + b) / 2 ^ i.succ := digitSum_repr (a + b) N le_rfl
    _ ≤ (a + b) - (∑ i ∈ Finset.range N, a / 2 ^ i.succ + ∑ i ∈ Finset.range N, b / 2 ^ i.succ) :=
        Nat.sub_le_sub_left hgrow _
    _ = (a - ∑ i ∈ Finset.range N, a / 2 ^ i.succ) + (b - ∑ i ∈ Finset.range N, b / 2 ^ i.succ) := by
        omega
    _ = (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
        rw [digitSum_repr a N hNa, digitSum_repr b N hNb]

lemma digitSum_mul_pow (k m : ℕ) : (Nat.digits 2 (m * 2 ^ k)).sum ≤ m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · have h := Nat.digits_base_pow_mul (b := 2) (k := k) (m := m) (by decide) hm
    rw [mul_comm (2 ^ k) m] at h
    rw [h, List.sum_append, List.sum_replicate, nsmul_zero, zero_add]
    exact Nat.digit_sum_le 2 m

lemma digitSum_bigsum (n : ℕ) (α : Fin n → ℕ) :
    (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    refine le_trans (digitSum_add _ _) ?_
    have hL := ih (fun i => α i.castSucc)
    have hR := digitSum_mul_pow n (α (Fin.last n))
    have hL' : (Nat.digits 2 (∑ i : Fin n, α i.castSucc * 2 ^ (i.castSucc : ℕ))).sum ≤ ∑ i : Fin n, α i.castSucc := by
      simpa [Fin.val_castSucc] using hL
    have hR' : (Nat.digits 2 (α (Fin.last n) * 2 ^ ((Fin.last n) : ℕ))).sum ≤ α (Fin.last n) := by
      simpa [Fin.val_last] using hR
    have hbound := Nat.add_le_add hL' hR'
    rwa [← Fin.sum_univ_castSucc] at hbound

lemma two_mul_bound (n : ℕ) (α : Fin n → ℕ) :
    2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n := by
  have h : 2 * ∑ j, α j * 2 ^ (j : ℕ) = ∑ j, α j * 2 ^ ((j : ℕ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_left_comm, ← pow_succ']
  calc
    2 * ∑ j, α j * 2 ^ (j : ℕ) = ∑ j, α j * 2 ^ ((j : ℕ) + 1) := h
    _ ≤ ∑ j, α j * 2 ^ n := by
      refine Finset.sum_le_sum ?_
      intro j _
      exact Nat.mul_le_mul_left (α j)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt j.isLt))
    _ = (∑ j, α j) * 2 ^ n := by rw [Finset.sum_mul]

end PEqualNP.Outside.L_gct_149

theorem PEqualNP.Outside.L_gct_149 : (∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n) := by
  intro n α
  exact ⟨PEqualNP.Outside.L_gct_149.digitSum_bigsum n α, PEqualNP.Outside.L_gct_149.two_mul_bound n α⟩
