/-
  BelyiAmicableCore.lean
  ======================
  Saf Lean 4 cekirdegiyle (sifir dis kutuphane, sifir sorry, sifir ozel aksiyom)
  secp256k1 <-> Ayna-Egri E_7(F_n) temel cebirsel teoremlerinin formal ispatlari:

    1. 1-Birim Eisenstein Kaymasi: N(pi) = P_secp ve N(pi + 1) = N_secp,
       P_secp ≡ 7 (mod 12), N_secp ≡ 1 (mod 12), beta_1 ve lam_1 eslesmeleri.
    2. Belyi L_{sqrt(-3)}^-1 kubik diskriminant ozdesligi (TUM tam sayilar v icin!):
       Delta_3(v) = 2^8 * 3^9 * v^2 * (v - 1).
    3. j = 0 Semaev f_4 lider B^0 Mordell blogu ozdesligi (TUM tam sayilar e2, e3, e4 icin!):
       e3^4 - 8*e2*e3^2*e4 + 16*e2^2*e4^2 - 64*e4^3 = (e3^2 - 4*e2*e4)^2 - 64*e4^3.
    4. Gercek 256-bit Genus-3 duzlem kuartigi C_3: Y^4 = X^3 + 7 uzerinde G_secp lifti
       ve L_{A_2}(1) = P_secp^2 + P_secp + 1 ≡ 0 (mod 3).
    5. Belyi L_2 & L_{sqrt(-3)} ortak 2-periyot cifti (u_a, u_b) == ker(3 - phi_2) kutup kokleri!
-/

namespace Secp256k1BelyiCore

def P_SECP : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
def N_SECP : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def GX_SECP : Nat := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
def GY_SECP : Nat := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
def YG_GENUS3 : Nat := 0x91B50266B3FB9078ABA19595872C0B4E64F1E6BFF173F4C28E3AB410D2778003

def BETA1 : Nat := 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
def BETA2 : Nat := 0x851695D49A83F8EF919BB86153CBCB16630FB68AED0A766A3EC693D68E6AFA40
def LAM1 : Nat := 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

def A_PI : Int := -64502973549206556628585045361533709078
def B_PI : Int := 303414439467246543595250775667605759171

def UA_PER2 : Nat := 0x4E5B571A13CB7EC6B1C50CF22E3E136F1DB28476CEB912D277191C0DA09806C5
def UB_PER2 : Nat := 0x7495A2EEAE04D5FE7AEE4E7DE43467843D90ED0614C960329797F5DCB2642380

def eisNorm (a b : Int) : Int := a * a - a * b + b * b

-- 1. 1-Birim Eisenstein Kaymasi & Mod 12 Dikotomisi
theorem eisenstein_norm_P : eisNorm A_PI B_PI = (P_SECP : Int) := by decide
theorem eisenstein_norm_N : eisNorm (A_PI + 1) B_PI = (N_SECP : Int) := by decide
theorem secp_mod12 : P_SECP % 12 = 7 := by decide
theorem mirror_mod12 : N_SECP % 12 = 1 := by decide
theorem beta1_cubic_unit : (BETA1 * BETA1 + BETA1 + 1) % P_SECP = 0 := by decide
theorem lam1_cubic_unit : (LAM1 * LAM1 + LAM1 + 1) % N_SECP = 0 := by decide
theorem pi_kills_beta1 : (A_PI + B_PI * (BETA1 : Int)) % (P_SECP : Int) = 0 := by decide
theorem varpi_kills_lam1 : ((A_PI + 1) + B_PI * (LAM1 : Int)) % (N_SECP : Int) = 0 := by decide

-- 2. Evrensel Belyi L_{sqrt(-3)}^-1 Kubik Diskriminant Teoremi (TUM v : Int icin!)
theorem belyi_s3_cubic_discriminant (v : Int) :
    let b : Int := 27 * v - 12
    let c : Int := 48
    let d : Int := -64
    b * b * c * c - 4 * c * c * c - 4 * b * b * b * d - 27 * d * d + 18 * b * c * d
      = 5038848 * v * v * (v - 1) := by
  dsimp only
  have h : ∀ x : Int,
      (27 * x - 12) * (27 * x - 12) * 48 * 48 - 4 * 48 * 48 * 48
        - 4 * (27 * x - 12) * (27 * x - 12) * (27 * x - 12) * (-64)
        - 27 * (-64) * (-64) + 18 * (27 * x - 12) * 48 * (-64)
      = 5038848 * x * x * (x - 1) := by
    intro x
    grind
  exact h v

-- 3. j = 0 Semaev f_4 Lider Mordell Blogu Ozdesligi (TUM e2, e3, e4 : Int icin!)
theorem semaev_f4_mordell_leading_block (e2 e3 e4 : Int) :
    e3 ^ 4 - 8 * e2 * e3 ^ 2 * e4 + 16 * e2 ^ 2 * e4 ^ 2 - 64 * e4 ^ 3
      = (e3 ^ 2 - 4 * e2 * e4) ^ 2 - 64 * e4 ^ 3 := by
  grind

-- 4. 256-bit Genus-3 Duzlem Kuartigi C_3: Y^4 = X^3 + 7 Uzerinde G_secp Lifti & |A_2| mod 3
theorem genus3_G_lift_exact :
    (YG_GENUS3 * YG_GENUS3) % P_SECP = GY_SECP ∧
    (YG_GENUS3 ^ 4) % P_SECP = (GX_SECP ^ 3 + 7) % P_SECP := by
  decide

theorem genus3_A2_order_div_by_3 : (P_SECP * P_SECP + P_SECP + 1) % 3 = 0 := by decide

-- 5. 256-bit Belyi Kutup-Periyot2 Ozdesligi: D_3(u_a) = D_3(u_b) = 0 (mod P_SECP)
def D3_ker13 (u : Int) : Int :=
  (u * u * u + 96 * u * u + 48 * u - 64) - 9 * (BETA2 : Int) * u * (u - 4) * (u - 4)

theorem belyi_pole_period2_ua : D3_ker13 (UA_PER2 : Int) % (P_SECP : Int) = 0 := by decide
theorem belyi_pole_period2_ub : D3_ker13 (UB_PER2 : Int) % (P_SECP : Int) = 0 := by decide

-- L_{sqrt(-3)}(u_a) = u_b ve L_{sqrt(-3)}(u_b) = u_a (kesirsiz carpim formu mod P_SECP!):
theorem belyi_Ls3_swap_ab :
    ((4 - (UA_PER2 : Int)) ^ 3 - 27 * (UA_PER2 : Int) ^ 2 * (UB_PER2 : Int)) % (P_SECP : Int) = 0 := by
  decide

theorem belyi_Ls3_swap_ba :
    ((4 - (UB_PER2 : Int)) ^ 3 - 27 * (UB_PER2 : Int) ^ 2 * (UA_PER2 : Int)) % (P_SECP : Int) = 0 := by
  decide

-- L_2(u_a) = u_b ve L_2(u_b) = u_a (kesirsiz carpim formu mod P_SECP!):
theorem belyi_L2_swap_ab :
    ((UA_PER2 : Int) * ((UA_PER2 : Int) + 8) ^ 3
      - 64 * (UB_PER2 : Int) * ((UA_PER2 : Int) - 1) ^ 3) % (P_SECP : Int) = 0 := by
  decide

theorem belyi_L2_swap_ba :
    ((UB_PER2 : Int) * ((UB_PER2 : Int) + 8) ^ 3
      - 64 * (UA_PER2 : Int) * ((UB_PER2 : Int) - 1) ^ 3) % (P_SECP : Int) = 0 := by
  decide

-- ============================================================================
-- 6. RIEMANN-HURWITZ SUPERELIPTIK ORTU CINS TEOREMI (C_{2k}: Y^(2k) = X^3 + B)
--    Her k >= 1 icin: 2*g(k) - 2 = 3*(k - 1) + (k - gcd(k, 3))
--    ve g(k) = 2k - 1 (3 nmid k) | g(k) = 2k - 2 (3 | k)!
-- ============================================================================
def superellipticGenus (k : Nat) : Nat :=
  (4 * k - 1 - Nat.gcd k 3) / 2

theorem gcd_k_3_cases (k : Nat) :
    (k % 3 = 0 → Nat.gcd k 3 = 3) ∧ (k % 3 ≠ 0 → Nat.gcd k 3 = 1) := by
  constructor
  · intro h0
    have hd : 3 ∣ k := Nat.dvd_of_mod_eq_zero h0
    exact Nat.gcd_eq_right hd
  · intro hne
    have hle : Nat.gcd k 3 ≤ 3 := Nat.gcd_le_right k (by decide)
    have hd3 : Nat.gcd k 3 ∣ 3 := Nat.gcd_dvd_right k 3
    have hdk : Nat.gcd k 3 ∣ k := Nat.gcd_dvd_left k 3
    have hpos : Nat.gcd k 3 ≥ 1 := Nat.gcd_pos_of_pos_right k (by decide)
    have hne2 : Nat.gcd k 3 ≠ 2 := by
      intro h2
      rw [h2] at hd3
      exact absurd hd3 (by decide)
    have hne3 : Nat.gcd k 3 ≠ 3 := by
      intro h3
      rw [h3] at hdk
      exact hne (Nat.mod_eq_zero_of_dvd hdk)
    omega

theorem riemann_hurwitz_div2_exact (k : Nat) (hk : k ≥ 1) :
    (4 * k - 1 - Nat.gcd k 3) % 2 = 0 := by
  by_cases h0 : k % 3 = 0
  · have hg := (gcd_k_3_cases k).1 h0
    rw [hg]; omega
  · have hg := (gcd_k_3_cases k).2 h0
    rw [hg]; omega

theorem riemann_hurwitz_genus_nondiv3 (k : Nat) (hk : k ≥ 1) (hnd : k % 3 ≠ 0) :
    superellipticGenus k = 2 * k - 1 := by
  unfold superellipticGenus
  have hg := (gcd_k_3_cases k).2 hnd
  rw [hg]; omega

theorem riemann_hurwitz_genus_div3 (k : Nat) (hk : k ≥ 1) (hd : k % 3 = 0) :
    superellipticGenus k = 2 * k - 2 := by
  unfold superellipticGenus
  have hg := (gcd_k_3_cases k).1 hd
  rw [hg]; omega

-- Tam Riemann-Hurwitz denklemi: 2*g - 2 = 3*(k - 1) + (k - gcd(k, 3)) (TUM k >= 1 icin!)
theorem riemann_hurwitz_exact_equation (k : Nat) (hk : k ≥ 1) :
    2 * superellipticGenus k - 2 = 3 * (k - 1) + (k - Nat.gcd k 3) := by
  by_cases h0 : k % 3 = 0
  · have hg := (gcd_k_3_cases k).1 h0
    have hgen := riemann_hurwitz_genus_div3 k hk h0
    have hk3 : k ≥ 3 := by omega
    rw [hg, hgen]; omega
  · have hg := (gcd_k_3_cases k).2 h0
    have hgen := riemann_hurwitz_genus_nondiv3 k hk h0
    rw [hg, hgen]; omega

-- ============================================================================
-- 7. SEMAEV f_3 VE f_4 EVRENSEL CEBIRSEL OZDESLIKLERI (TUM x1,x2,x3,x4,B : Int!)
-- ============================================================================
def semaev_f3 (x1 x2 x3 B : Int) : Int :=
  (x1 - x2) ^ 2 * x3 ^ 2
    - 2 * (x1 * x2 * (x1 + x2) + 2 * B) * x3
    + (x1 * x2) ^ 2 - 4 * B * (x1 + x2)

-- Tam S_3 simetrisi:
theorem semaev_f3_sym12 (x1 x2 x3 B : Int) :
    semaev_f3 x1 x2 x3 B = semaev_f3 x2 x1 x3 B := by
  unfold semaev_f3; grind

theorem semaev_f3_sym23 (x1 x2 x3 B : Int) :
    semaev_f3 x1 x2 x3 B = semaev_f3 x1 x3 x2 B := by
  unfold semaev_f3; grind

-- j = 0 (A = 0) evrensel mu_3-esdegiskenlik ozdesligi (HER degisgenli halkada gecerli!):
theorem semaev_f3_mu3_equivariant_universal (x1 x2 x3 B w : Int) :
    semaev_f3 (w * x1) (w * x2) (w * x3) B - w * semaev_f3 x1 x2 x3 B
      = w * (w ^ 3 - 1) * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * x1 * x2 * (x1 + x2) * x3 + (x1 * x2) ^ 2) := by
  unfold semaev_f3; grind

-- Semaev f_4 = Res_x(f_3(x1, x2, x), f_3(x3, x4, x)) Sylvester resultanti:
def semaev_f4_res (x1 x2 x3 x4 B : Int) : Int :=
  let a1 := (x1 - x2) ^ 2
  let b1 := -2 * (x1 * x2 * (x1 + x2) + 2 * B)
  let c1 := (x1 * x2) ^ 2 - 4 * B * (x1 + x2)
  let a2 := (x3 - x4) ^ 2
  let b2 := -2 * (x3 * x4 * (x3 + x4) + 2 * B)
  let c2 := (x3 * x4) ^ 2 - 4 * B * (x3 + x4)
  (a1 * c2 - a2 * c1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)

-- 18-terimli kapali j = 0 simetrik Semaev f_4 formu:
def semaev_f4_sym18 (x1 x2 x3 x4 B : Int) : Int :=
  let e1 := x1 + x2 + x3 + x4
  let e2 := x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4
  let e3 := x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4
  let e4 := x1 * x2 * x3 * x4
  (-64 * e1 ^ 3 * B ^ 3
   + 256 * e1 * e2 * B ^ 3
   + 16 * e1 ^ 2 * e2 ^ 2 * B ^ 2
   - 64 * e2 ^ 3 * B ^ 2
   - 512 * e3 * B ^ 3
   + 32 * e1 * e2 * e3 * B ^ 2
   + 192 * e3 ^ 2 * B ^ 2
   - 8 * e1 * e2 * e3 ^ 2 * B
   - 24 * e3 ^ 3 * B
   + e3 ^ 4
   - 192 * e1 ^ 2 * e4 * B ^ 2
   + 256 * e2 * e4 * B ^ 2
   + 32 * e1 * e2 ^ 2 * e4 * B
   + 32 * e2 * e3 * e4 * B
   - 8 * e2 * e3 ^ 2 * e4
   - 192 * e1 * e4 ^ 2 * B
   + 16 * e2 ^ 2 * e4 ^ 2
   - 64 * e4 ^ 3)

-- TUM x1, x2, x3, x4, B : Int icin 18-terimli kapali j=0 Semaev f_4 teoremi!
theorem semaev_f4_exact_18terms (x1 x2 x3 x4 B : Int) :
    semaev_f4_res x1 x2 x3 x4 B = semaev_f4_sym18 x1 x2 x3 x4 B := by
  unfold semaev_f4_res semaev_f4_sym18
  grind

end Secp256k1BelyiCore
