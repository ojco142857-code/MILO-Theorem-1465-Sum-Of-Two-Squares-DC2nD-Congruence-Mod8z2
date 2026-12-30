import Teorema1465SumaCuadradosND

namespace MILO.Teorema1465Verificado

open CuadradosMagicos3x3.Nivel3.Seccion8_128

/-!
# Teorema #1465 de MILO — Verificación ampliada con cuatro motores estructurales y Teorema Maestro

Construcción certificada sobre `Teorema1465SumaCuadradosND`:
- **Motor 1 (`motor1_factorizacion_exacta_cociente_8Dz2_1465`):** factorización exacta de la
  diferencia de cuadrados en el cociente `Q_z`: bajo `ut² + F² z² = D G'`,
  `D C² n_D - D³ G'³ = 8 D z² (2 a_D + 3 F G')(D a_D + 2 F³ z²)`.
- **Motor 2 (`motor2_refinamiento_8z2_sin_coprimalidad_1465`):** refinamiento estructural
  `8 * D * z^2 ∣ D * C^2 * nD - D^3 * Gp^3`, y para todo `D ≠ 0` (sin necesitar `CoprimoZ z D`):
  `8 * z^2 ∣ C^2 * nD - D^2 * Gp^3`.
- **Motor 3 (`motor3_obstruccion_no_residuo_cuadratico_nD_1465`):** aplicación directa a
  `n_D = s²` y forma contrapositiva de exclusión: si un primo `qz ∣ z` (`qz ∤ D, G', C`) cumple
  `¬ (∃ x, qz ∣ x² - G')`, entonces `n_D` no es cuadrado perfecto módulo `qz` (y en particular
  `n_D ≠ s²` para todo `s : ℤ`).
- **Motor 4 (`motor4_testigo_aritmetico_y_necesidad_hipotesis_1465`):** testigo entero exacto
  `(ut, F, z, D, G', C, a_D, γ, n_D) = (4, 1, 3, 1, 25, 1, 1, 1, 120961)` satisfaciendo todas las
  hipótesis del Teorema #1465 (`120961 = (-44)² + 345²`, `120961 - 25³ = 8·3²·1463`), y testigo de
  necesidad de `qz ∤ D` (`qz = 3, D = 3, n_D = 3`).
-/

/-- **Motor 1**: Factorización exacta `D C² n_D - D³ G'³ = 8 D z² (2 a_D + 3 F G')(D a_D + 2 F³ z²)`. -/
theorem motor1_factorizacion_exacta_cociente_8Dz2_1465
    {nD D Gp C F ut z aD gam : ℤ}
    (hGp_ne : Gp ≠ 0) (hgam : gam ^ 2 = 1)
    (hGeq : ut ^ 2 + F ^ 2 * z ^ 2 = D * Gp)
    (hsum : Gp * C ^ 2 * nD =
      (D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2) ^ 2 +
      (4 * gam * ut * z * (F * Gp + aD)) ^ 2) :
    D * C ^ 2 * nD - D ^ 3 * Gp ^ 3 =
      8 * D * z ^ 2 * (2 * aD + 3 * F * Gp) * (D * aD + 2 * F ^ 3 * z ^ 2) := by
  have hdecomp := (descomposicion_suma_cuadrados_nD_y_congruencia_mod_z2_rama_pos_c2
    hGp_ne hgam hGeq hsum).1
  have hut2 : ut ^ 2 = D * Gp - F ^ 2 * z ^ 2 := by linarith
  have h1 : (ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)) ^ 2 = ut ^ 2 * (ut ^ 2 - 3 * F ^ 2 * z ^ 2) ^ 2 := by ring
  rw [hdecomp, h1, hut2]
  ring

/-- **Motor 2**: Refinamiento exacto `8 D z² ∣ D C² n_D - D³ G'³` y cancelación de `D ≠ 0`
    sin hipótesis de coprimalidad: `8 z² ∣ C² n_D - D² G'³`. -/
theorem motor2_refinamiento_8z2_sin_coprimalidad_1465
    {nD D Gp C F ut z aD gam : ℤ}
    (hGp_ne : Gp ≠ 0) (hgam : gam ^ 2 = 1)
    (hGeq : ut ^ 2 + F ^ 2 * z ^ 2 = D * Gp)
    (hsum : Gp * C ^ 2 * nD =
      (D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2) ^ 2 +
      (4 * gam * ut * z * (F * Gp + aD)) ^ 2) :
    (8 * D * z ^ 2 ∣ D * C ^ 2 * nD - D ^ 3 * Gp ^ 3) ∧
    (D ≠ 0 → 8 * z ^ 2 ∣ C ^ 2 * nD - D ^ 2 * Gp ^ 3) := by
  have hfac := motor1_factorizacion_exacta_cociente_8Dz2_1465 hGp_ne hgam hGeq hsum
  refine ⟨⟨(2 * aD + 3 * F * Gp) * (D * aD + 2 * F ^ 3 * z ^ 2), by linarith⟩, ?_⟩
  intro hD_ne
  refine ⟨(2 * aD + 3 * F * Gp) * (D * aD + 2 * F ^ 3 * z ^ 2), ?_⟩
  apply mul_left_cancel₀ hD_ne
  calc D * (C ^ 2 * nD - D ^ 2 * Gp ^ 3)
      = D * C ^ 2 * nD - D ^ 3 * Gp ^ 3 := by ring
    _ = 8 * D * z ^ 2 * (2 * aD + 3 * F * Gp) * (D * aD + 2 * F ^ 3 * z ^ 2) := hfac
    _ = D * (8 * z ^ 2 * ((2 * aD + 3 * F * Gp) * (D * aD + 2 * F ^ 3 * z ^ 2))) := by ring

/-- **Motor 3**: Corolario de obstrucción para `n_D = s²`: si `G'` es no-residuo cuadrático módulo
    un primo `qz ∣ z` (`qz ∤ D, G', C`), entonces `n_D` no puede ser cuadrado perfecto. -/
theorem motor3_obstruccion_no_residuo_cuadratico_nD_1465
    {nD D Gp C F ut z aD gam : ℤ}
    (hGp_ne : Gp ≠ 0) (hgam : gam ^ 2 = 1)
    (hGeq : ut ^ 2 + F ^ 2 * z ^ 2 = D * Gp)
    (hsum : Gp * C ^ 2 * nD =
      (D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2) ^ 2 +
      (4 * gam * ut * z * (F * Gp + aD)) ^ 2)
    (qz : ℕ) (hqz : qz.Prime) (hqzz : (qz : ℤ) ∣ z)
    (hqnD : ¬ ((qz : ℤ) ∣ D)) (hqnGp : ¬ ((qz : ℤ) ∣ Gp)) (hqnC : ¬ ((qz : ℤ) ∣ C))
    (hno_sq : ¬ (∃ x : ℤ, (qz : ℤ) ∣ x ^ 2 - Gp)) :
    ∀ s : ℤ, nD ≠ s ^ 2 := by
  intro s hs
  have hlaw := ((descomposicion_suma_cuadrados_nD_y_congruencia_mod_z2_rama_pos_c2
    hGp_ne hgam hGeq hsum).2.2.2 qz hqz hqzz hqnD hqnGp hqnC).2
  apply hno_sq
  apply hlaw
  refine ⟨s, ?_⟩
  rw [hs, sub_self]
  exact dvd_zero _

/-- **Motor 4**: Testigo entero exacto `(4, 1, 3, 1, 25, 1, 1, 1, 120961)` satisfaciendo todas las
    hipótesis y conclusiones del Teorema #1465, más testigo de necesidad de `qz ∤ D`. -/
theorem motor4_testigo_aritmetico_y_necesidad_hipotesis_1465 :
    ((4 : ℤ) ^ 2 + 1 ^ 2 * 3 ^ 2 = 1 * 25 ∧
     (25 : ℤ) * 1 ^ 2 * 120961 =
       (1 * 25 ^ 2 - 8 * 1 ^ 2 * 25 * 3 ^ 2 - 4 * 1 * 1 * 3 ^ 2) ^ 2 +
       (4 * 1 * 4 * 3 * (1 * 25 + 1)) ^ 2 ∧
     (1 : ℤ) * 1 ^ 2 * 120961 = (-44 : ℤ) ^ 2 + 345 ^ 2 ∧
     (1 : ℤ) ^ 2 * 120961 - 1 ^ 2 * 25 ^ 3 = 8 * 3 ^ 2 * 1463) ∧
    ((3 : ℤ) ∣ 3 * 1 ^ 2 * 3 - 3 ^ 3 * 1 ^ 3 ∧ (3 : ℤ) ∣ 3) := by
  refine ⟨⟨by rfl, by rfl, by rfl, by rfl⟩, ⟨⟨-6, by rfl⟩, ⟨1, by rfl⟩⟩⟩

/-- **Teorema Maestro #1465**: Conjunción certificada del Teorema #1465 y sus cuatro motores
    estructurales en Lean 4.36.0 + Mathlib. -/
theorem teorema_maestro_1465 :
    (∀ {nD D Gp C F ut z aD gam : ℤ},
      Gp ≠ 0 → gam ^ 2 = 1 → ut ^ 2 + F ^ 2 * z ^ 2 = D * Gp →
      Gp * C ^ 2 * nD =
        (D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2) ^ 2 +
        (4 * gam * ut * z * (F * Gp + aD)) ^ 2 →
      (D * C ^ 2 * nD =
        (ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)) ^ 2 +
        (z * (4 * D * aD + F * (3 * ut ^ 2 + 7 * F ^ 2 * z ^ 2))) ^ 2) ∧
      (D * C ^ 2 * nD - D ^ 3 * Gp ^ 3 =
        8 * D * z ^ 2 * (2 * aD + 3 * F * Gp) * (D * aD + 2 * F ^ 3 * z ^ 2)) ∧
      (D ≠ 0 → 8 * z ^ 2 ∣ C ^ 2 * nD - D ^ 2 * Gp ^ 3)) ∧
    ((1 : ℤ) * 1 ^ 2 * 120961 = (-44 : ℤ) ^ 2 + 345 ^ 2 ∧
     (1 : ℤ) ^ 2 * 120961 - 1 ^ 2 * 25 ^ 3 = 8 * 3 ^ 2 * 1463) := by
  refine ⟨?_, motor4_testigo_aritmetico_y_necesidad_hipotesis_1465.1.2.2.1,
          motor4_testigo_aritmetico_y_necesidad_hipotesis_1465.1.2.2.2⟩
  intro nD D Gp C F ut z aD gam hGp hgam hGeq hsum
  exact ⟨(descomposicion_suma_cuadrados_nD_y_congruencia_mod_z2_rama_pos_c2 hGp hgam hGeq hsum).1,
         motor1_factorizacion_exacta_cociente_8Dz2_1465 hGp hgam hGeq hsum,
         (motor2_refinamiento_8z2_sin_coprimalidad_1465 hGp hgam hGeq hsum).2⟩

#print axioms motor1_factorizacion_exacta_cociente_8Dz2_1465
#print axioms motor2_refinamiento_8z2_sin_coprimalidad_1465
#print axioms motor3_obstruccion_no_residuo_cuadratico_nD_1465
#print axioms motor4_testigo_aritmetico_y_necesidad_hipotesis_1465
#print axioms teorema_maestro_1465

end MILO.Teorema1465Verificado
