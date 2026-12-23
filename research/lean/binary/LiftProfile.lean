import LiftBudget

/-!
# The same observed clause and occurrence profile under a cap on auxiliaries
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ γ : ℝ}

def Against (Y : Alphabet h M) (hp : 0 < M) (ε γ x α : ℝ) : Prop :=
  ∀ P, PolyBound P → ∀ y : ℝ, 0 < y → ∀ᶠ m : ℕ in atTop,
      ∀ {l : ℕ} {a₀ : Fin l → ℕ} (V : ∀ i, Piece (m*h) (a₀ i)),
      (l:ℝ) ≤ P (m*h) * (2:ℝ)^(ε*(m*h:ℕ)) → (∀ i, (a₀ i:ℝ) ≤ γ*(m*h:ℕ)) →
      (∀ i, Projected.Width (V i) 2) → Tuned.projections a₀ V ⊆ sol (input m Y) →
      y ≤ (law m Y hp).mass (Tuned.projections a₀ V) →
      ∃ i, Dominates (input m Y) (observed (V i)) ε x α

/-- On any given block the finite weighted obstruction implies the profile
at all polynomial prefactors once there is a strict rate gap. -/
theorem against {hp : 0 < M} (hh : 0 < h) (he : 0 < ε)
    (hd : ε*Real.log 2 + ε^(α/256)*γ < ((1+α/8)*ε)*Real.log 2)
    (hc : ∀ m, Curve (input m Y) (law m Y hp) ε x α (ε^(α/256)) ((1+α/8)*ε)) :
    Against Y hp ε γ x α := by
  intro P hP y hy
  filter_upwards [(sizes hh).eventually (pay hP hy hd)] with m hm
  intro l a₀ V hl hb hw hs hn
  refine (hc m).obstruction V hw hs ?_
  exact lt_of_le_of_lt (cap (by positivity) hb)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le)
      (hm.trans_le (mul_le_mul_of_nonneg_right hn (by positivity))))

/-- The same positive input and distribution work at all polynomial
prefactors and at any prescribed positive covered mass. -/
def Hard (ε γ x α : ℝ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ ∃ (F : ∀ m : ℕ, CNF (m*h)) (μ : ∀ m : ℕ, Law (m*h)),
    (∀ m, positiveInput 2 (F m) ∧ (μ m).mass (sol (F m)) = 1) ∧
    ∀ P, PolyBound P → ∀ y : ℝ, 0 < y → ∀ᶠ m : ℕ in atTop,
      ∀ {l : ℕ} {a₀ : Fin l → ℕ} (V : ∀ i, Piece (m*h) (a₀ i)),
      (l:ℝ) ≤ P (m*h) * (2:ℝ)^(ε*(m*h:ℕ)) → (∀ i, (a₀ i:ℝ) ≤ γ*(m*h:ℕ)) →
      (∀ i, Projected.Width (V i) 2) → Tuned.projections a₀ V ⊆ sol (F m) →
      y ≤ (μ m).mass (Tuned.projections a₀ V) →
      ∃ i, Dominates (F m) (observed (V i)) ε x α

theorem capped (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ γ : ℝ, γ ≤ ε^(1-α/512) → Hard ε γ x α := by
  filter_upwards [weighted hx hx' ha hu,saving ha,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ε he hd hε
  obtain ⟨h,M,Y,hp,hh,hc⟩ := he
  intro γ hγ
  refine ⟨h,hh,fun m => input m Y,fun m => law m Y hp,
    fun m => ⟨(hc m).positive,(hc m).full⟩,?_⟩
  exact against hh hε.1 (hd γ hγ) hc

theorem profile {γ : ℝ → ℝ} (hg : Subpower γ)
    (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Hard ε (γ ε) x α := by
  filter_upwards [capped hx hx' ha hu,hg.2 (α/512) (by positivity)] with ε hh h
  exact hh _ h

end
end Flagship.Binary.Lift
