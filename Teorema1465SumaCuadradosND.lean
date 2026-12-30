import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3.Nivel3.Seccion8_128

/-!
# Teorema #1465 de MILO (`descomposicion_suma_cuadrados_nD_y_congruencia_mod_z2_rama_pos_c2`)

Extracto autocontenido de `FORMAL_N3/SumaCuadradosND_ModZ2_y_ComposicionC1_8_128.lean`
(Sección 8.128, líneas 37–243).
-/

def CoprimoZ (a b : ℤ) : Prop := ∃ u v : ℤ, u * a + v * b = 1

private lemma coprimo_sq_left {a b : ℤ} (h : CoprimoZ a b) : CoprimoZ (a ^ 2) b := by
  rcases h with ⟨u, v, huv⟩
  refine ⟨u ^ 2, v * (2 - v * b), ?_⟩
  have h1 : u * a = 1 - v * b := by linarith
  have h2 : u ^ 2 * a ^ 2 = (1 - v * b) ^ 2 := by
    calc u ^ 2 * a ^ 2 = (u * a) ^ 2 := by ring
    _ = (1 - v * b) ^ 2 := by rw [h1]
  linarith

private lemma dvd_of_coprimo_mul {m a b : ℤ} (hcop : CoprimoZ m a) (hd : m ∣ a * b) : m ∣ b := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hd with ⟨k, hk⟩
  refine ⟨u * b + v * k, ?_⟩
  calc
    b = 1 * b := by ring
    _ = (u * m + v * a) * b := by rw [huv]
    _ = u * m * b + v * (a * b) := by ring
    _ = u * m * b + v * (m * k) := by rw [hk]
    _ = m * (u * b + v * k) := by ring

private lemma int_prime_dvd_mul {ℓ : ℕ} {a b : ℤ} (hℓ : ℓ.Prime)
    (hd : (ℓ : ℤ) ∣ a * b) : (ℓ : ℤ) ∣ a ∨ (ℓ : ℤ) ∣ b := by
  have hnat : ℓ ∣ a.natAbs * b.natAbs := by
    rcases hd with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    rw [← Int.natAbs_mul, hk, Int.natAbs_mul, Int.natAbs_natCast]
  rcases hℓ.dvd_mul.mp hnat with ha | hb
  · left
    rcases ha with ⟨t, ht⟩
    have hzt : (a.natAbs : ℤ) = (ℓ : ℤ) * (t : ℤ) := by rw [ht]; push_cast; ring
    cases Int.natAbs_eq a with
    | inl h => exact ⟨t, by linarith⟩
    | inr h => exact ⟨-(t : ℤ), by linarith⟩
  · right
    rcases hb with ⟨t, ht⟩
    have hzt : (b.natAbs : ℤ) = (ℓ : ℤ) * (t : ℤ) := by rw [ht]; push_cast; ring
    cases Int.natAbs_eq b with
    | inl h => exact ⟨t, by linarith⟩
    | inr h => exact ⟨-(t : ℤ), by linarith⟩

private lemma int_prime_dvd_sq {ℓ : ℕ} {a : ℤ} (hℓ : ℓ.Prime) (hd : (ℓ : ℤ) ∣ a ^ 2) :
    (ℓ : ℤ) ∣ a := by
  have h : (ℓ : ℤ) ∣ a * a := by simpa [sq] using hd
  rcases int_prime_dvd_mul hℓ h with h1 | h2
  · exact h1
  · exact h2

private lemma int_prime_dvd_pow {ℓ : ℕ} {a : ℤ} (hℓ : ℓ.Prime) :
    ∀ k : ℕ, (ℓ : ℤ) ∣ a ^ k → (ℓ : ℤ) ∣ a
  | 0, hd => by
      exfalso
      rcases hd with ⟨t, ht⟩
      have : ℓ ∣ 1 := ⟨t.natAbs, by
        have := congrArg Int.natAbs ht
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using this⟩
      exact hℓ.ne_one (Nat.dvd_one.mp this)
  | k + 1, hd => by
      rw [pow_succ] at hd
      rcases int_prime_dvd_mul hℓ hd with hk | ha
      · exact int_prime_dvd_pow hℓ k hk
      · exact ha

private lemma coprimo_prime_of_not_dvd {p : ℕ} {a : ℤ} (hp : p.Prime)
    (hnd : ¬ ((p : ℤ) ∣ a)) : CoprimoZ (p : ℤ) a := by
  have hna : ¬ (p ∣ a.natAbs) := by
    intro hd
    apply hnd
    rcases hd with ⟨t, ht⟩
    have hzt : (a.natAbs : ℤ) = (p : ℤ) * (t : ℤ) := by rw [ht]; push_cast; ring
    cases Int.natAbs_eq a with
    | inl h => exact ⟨t, by linarith⟩
    | inr h => exact ⟨-(t : ℤ), by linarith⟩
  have hcop : Nat.Coprime p a.natAbs := hp.coprime_iff_not_dvd.mpr hna
  have hbez := Nat.gcd_eq_gcd_ab p a.natAbs
  rw [hcop.gcd_eq_one] at hbez
  have hbez' : (1 : ℤ) = (p : ℤ) * Nat.gcdA p a.natAbs + (a.natAbs : ℤ) * Nat.gcdB p a.natAbs := by
    simpa [Nat.cast_one] using hbez
  cases Int.natAbs_eq a with
  | inl h =>
    refine ⟨Nat.gcdA p a.natAbs, Nat.gcdB p a.natAbs, ?_⟩
    have hmul : (a.natAbs : ℤ) * Nat.gcdB p a.natAbs = Nat.gcdB p a.natAbs * a := by
      rw [← h]; ring
    linarith
  | inr h =>
    refine ⟨Nat.gcdA p a.natAbs, -Nat.gcdB p a.natAbs, ?_⟩
    have hmul : (a.natAbs : ℤ) * Nat.gcdB p a.natAbs = (-Nat.gcdB p a.natAbs) * a := by
      calc
        (a.natAbs : ℤ) * Nat.gcdB p a.natAbs
          = (-Nat.gcdB p a.natAbs) * (-(a.natAbs : ℤ)) := by ring
        _ = (-Nat.gcdB p a.natAbs) * a := by rw [← h]
    linarith

/-! ### 1. Teorema 1 — Descomposición exacta `D C^2 n_D = U_0^2 + W_+^2` y congruencia mod `z^2` en rama positiva -/

theorem descomposicion_suma_cuadrados_nD_y_congruencia_mod_z2_rama_pos_c2
    {nD D Gp C F ut z aD gam : ℤ}
    (hGp_ne : Gp ≠ 0)
    (hgam : gam ^ 2 = 1)
    (hGeq : ut ^ 2 + F ^ 2 * z ^ 2 = D * Gp)
    (hsum : Gp * C ^ 2 * nD =
      (D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2) ^ 2 +
      (4 * gam * ut * z * (F * Gp + aD)) ^ 2) :
    (D * C ^ 2 * nD =
      (ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)) ^ 2 +
      (z * (4 * D * aD + F * (3 * ut ^ 2 + 7 * F ^ 2 * z ^ 2))) ^ 2) ∧
    (z ^ 2 ∣ D * C ^ 2 * nD - D ^ 3 * Gp ^ 3) ∧
    (CoprimoZ z D → z ^ 2 ∣ C ^ 2 * nD - D ^ 2 * Gp ^ 3) ∧
    (∀ qz : ℕ, qz.Prime → (qz : ℤ) ∣ z → ¬ ((qz : ℤ) ∣ D) → ¬ ((qz : ℤ) ∣ Gp) → ¬ ((qz : ℤ) ∣ C) →
      ¬ ((qz : ℤ) ∣ nD) ∧ ((∃ t : ℤ, (qz : ℤ) ∣ t ^ 2 - nD) → ∃ x : ℤ, (qz : ℤ) ∣ x ^ 2 - Gp)) := by
  have hU_id : D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2 =
      Gp * (ut ^ 2 - 3 * F ^ 2 * z ^ 2) - 4 * F * z ^ 2 * (F * Gp + aD) := by
    have hDG : D * Gp = ut ^ 2 + F ^ 2 * z ^ 2 := hGeq.symm
    calc
      D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2
        = (D * Gp) * Gp - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2 := by ring
      _ = (ut ^ 2 + F ^ 2 * z ^ 2) * Gp - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2 := by rw [hDG]
      _ = Gp * (ut ^ 2 - 3 * F ^ 2 * z ^ 2) - 4 * F * z ^ 2 * (F * Gp + aD) := by ring
  have hmul_Gp2 : Gp ^ 2 * (D * C ^ 2 * nD) =
      Gp ^ 2 * ((ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)) ^ 2 +
        (z * (4 * D * aD + F * (3 * ut ^ 2 + 7 * F ^ 2 * z ^ 2))) ^ 2) := by
    have hDG : D * Gp = ut ^ 2 + F ^ 2 * z ^ 2 := hGeq.symm
    calc
      Gp ^ 2 * (D * C ^ 2 * nD)
        = (D * Gp) * (Gp * C ^ 2 * nD) := by ring
      _ = (ut ^ 2 + F ^ 2 * z ^ 2) *
          ((D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2) ^ 2 +
            (4 * gam * ut * z * (F * Gp + aD)) ^ 2) := by rw [hDG, hsum]
      _ = (ut ^ 2 + F ^ 2 * z ^ 2) *
          ((Gp * (ut ^ 2 - 3 * F ^ 2 * z ^ 2) - 4 * F * z ^ 2 * (F * Gp + aD)) ^ 2 +
            gam ^ 2 * (16 * ut ^ 2 * z ^ 2 * (F * Gp + aD) ^ 2)) := by rw [hU_id]; ring
      _ = (ut ^ 2 + F ^ 2 * z ^ 2) *
          ((Gp * (ut ^ 2 - 3 * F ^ 2 * z ^ 2) - 4 * F * z ^ 2 * (F * Gp + aD)) ^ 2 +
            1 * (16 * ut ^ 2 * z ^ 2 * (F * Gp + aD) ^ 2)) := by rw [hgam]
      _ = (Gp * (ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2))) ^ 2 +
          (z * (4 * (ut ^ 2 + F ^ 2 * z ^ 2) * aD + F * Gp * (3 * ut ^ 2 + 7 * F ^ 2 * z ^ 2))) ^ 2 := by ring
      _ = (Gp * (ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2))) ^ 2 +
          (z * (4 * (D * Gp) * aD + F * Gp * (3 * ut ^ 2 + 7 * F ^ 2 * z ^ 2))) ^ 2 := by rw [hGeq]
      _ = Gp ^ 2 * ((ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)) ^ 2 +
            (z * (4 * D * aD + F * (3 * ut ^ 2 + 7 * F ^ 2 * z ^ 2))) ^ 2) := by ring
  have hGp2_ne : Gp ^ 2 ≠ 0 := pow_ne_zero 2 hGp_ne
  have hdecomp : D * C ^ 2 * nD =
      (ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)) ^ 2 +
      (z * (4 * D * aD + F * (3 * ut ^ 2 + 7 * F ^ 2 * z ^ 2))) ^ 2 :=
    mul_left_cancel₀ hGp2_ne hmul_Gp2
  have hz2_diff : z ^ 2 ∣ D * C ^ 2 * nD - D ^ 3 * Gp ^ 3 := by
    refine ⟨(4 * D * aD + F * (3 * ut ^ 2 + 7 * F ^ 2 * z ^ 2)) ^ 2 -
      F ^ 2 * (3 * ut ^ 2 - F ^ 2 * z ^ 2) ^ 2, ?_⟩
    have hcub : (ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)) ^ 2 - D ^ 3 * Gp ^ 3 =
        -(z ^ 2 * (F ^ 2 * (3 * ut ^ 2 - F ^ 2 * z ^ 2) ^ 2)) := by
      have : D ^ 3 * Gp ^ 3 = (D * Gp) ^ 3 := by ring
      rw [this, ← hGeq]; ring
    calc
      D * C ^ 2 * nD - D ^ 3 * Gp ^ 3
        = ((ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)) ^ 2 - D ^ 3 * Gp ^ 3) +
          (z * (4 * D * aD + F * (3 * ut ^ 2 + 7 * F ^ 2 * z ^ 2))) ^ 2 := by rw [hdecomp]; ring
      _ = -(z ^ 2 * (F ^ 2 * (3 * ut ^ 2 - F ^ 2 * z ^ 2) ^ 2)) +
          (z * (4 * D * aD + F * (3 * ut ^ 2 + 7 * F ^ 2 * z ^ 2))) ^ 2 := by rw [hcub]
      _ = z ^ 2 * ((4 * D * aD + F * (3 * ut ^ 2 + 7 * F ^ 2 * z ^ 2)) ^ 2 -
            F ^ 2 * (3 * ut ^ 2 - F ^ 2 * z ^ 2) ^ 2) := by ring
  refine ⟨hdecomp, hz2_diff, ?_, ?_⟩
  · intro hcop
    have hmul : z ^ 2 ∣ D * (C ^ 2 * nD - D ^ 2 * Gp ^ 3) := by
      have : D * (C ^ 2 * nD - D ^ 2 * Gp ^ 3) = D * C ^ 2 * nD - D ^ 3 * Gp ^ 3 := by ring
      rw [this]; exact hz2_diff
    exact dvd_of_coprimo_mul (coprimo_sq_left hcop) hmul
  · intro qz hqz hqzz hqnD hqnGp hqnC
    have hq_diff : (qz : ℤ) ∣ D * (C ^ 2 * nD - D ^ 2 * Gp ^ 3) := by
      have h1 : (qz : ℤ) ∣ z ^ 2 := by rcases hqzz with ⟨k, hk⟩; exact ⟨(qz : ℤ) * k ^ 2, by rw [hk]; ring⟩
      have h2 := dvd_trans h1 hz2_diff
      have heq : D * (C ^ 2 * nD - D ^ 2 * Gp ^ 3) = D * C ^ 2 * nD - D ^ 3 * Gp ^ 3 := by ring
      rw [heq]; exact h2
    have hq_sub : (qz : ℤ) ∣ C ^ 2 * nD - D ^ 2 * Gp ^ 3 :=
      (int_prime_dvd_mul hqz hq_diff).resolve_left hqnD
    have hq_nnD : ¬ ((qz : ℤ) ∣ nD) := by
      intro hqn
      have hqDG : (qz : ℤ) ∣ D ^ 2 * Gp ^ 3 := by
        rcases hqn with ⟨k1, hk1⟩; rcases hq_sub with ⟨k2, hk2⟩
        exact ⟨C ^ 2 * k1 - k2, by rw [hk1] at hk2; linarith⟩
      rcases int_prime_dvd_mul hqz hqDG with hD2 | hG3
      · exact hqnD (int_prime_dvd_sq hqz hD2)
      · exact hqnGp (int_prime_dvd_pow hqz 3 hG3)
    refine ⟨hq_nnD, ?_⟩
    rintro ⟨t, ht⟩
    have hqn_DG : ¬ ((qz : ℤ) ∣ D * Gp) := fun hd =>
      (int_prime_dvd_mul hqz hd).elim hqnD hqnGp
    rcases coprimo_prime_of_not_dvd hqz hqn_DG with ⟨u, v, huv⟩
    refine ⟨v * (C * t), ?_⟩
    have hrel : (qz : ℤ) ∣ (C * t) ^ 2 - (D * Gp) ^ 2 * Gp := by
      rcases ht with ⟨k1, hk1⟩; rcases hq_sub with ⟨k2, hk2⟩
      refine ⟨C ^ 2 * k1 + k2, ?_⟩
      calc
        (C * t) ^ 2 - (D * Gp) ^ 2 * Gp
          = C ^ 2 * (t ^ 2 - nD) + (C ^ 2 * nD - D ^ 2 * Gp ^ 3) := by ring
        _ = C ^ 2 * ((qz : ℤ) * k1) + (qz : ℤ) * k2 := by rw [hk1, hk2]
        _ = (qz : ℤ) * (C ^ 2 * k1 + k2) := by ring
    rcases hrel with ⟨kr, hkr⟩
    have hv : v * (D * Gp) = 1 - u * (qz : ℤ) := by linarith
    refine ⟨v ^ 2 * kr + Gp * (u ^ 2 * (qz : ℤ) - 2 * u), ?_⟩
    have hmul : (v * (C * t)) ^ 2 - (v * (D * Gp)) ^ 2 * Gp = (qz : ℤ) * (v ^ 2 * kr) := by
      calc
        (v * (C * t)) ^ 2 - (v * (D * Gp)) ^ 2 * Gp
          = v ^ 2 * ((C * t) ^ 2 - (D * Gp) ^ 2 * Gp) := by ring
        _ = v ^ 2 * ((qz : ℤ) * kr) := by rw [hkr]
        _ = (qz : ℤ) * (v ^ 2 * kr) := by ring
    rw [hv] at hmul; linarith

#print axioms descomposicion_suma_cuadrados_nD_y_congruencia_mod_z2_rama_pos_c2

end CuadradosMagicos3x3.Nivel3.Seccion8_128
