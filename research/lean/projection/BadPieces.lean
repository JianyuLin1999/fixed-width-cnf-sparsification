import ReverseProbes

/-!
# A common hard input for every member of a predetermined dictionary
-/
namespace Robust
open Finset Typical
open scoped Classical
noncomputable section
variable {X L R : Type} [Fintype L] [Fintype R] [Nonempty L]
  {u : Test} {b κ : ℝ} {I : Finset (Matrix L R)} {μ : Matrix L R → ℝ}

def exceptional (D : Finset (Finset X)) (S : Matrix L R → Finset X)
    (u : Test) (I : Finset (Matrix L R)) :=
  I.filter fun H => ∃ W ∈ D, strong u (S H) W

theorem many (A : X → Finset L) (Z : X → Finset R)
    (S : Matrix L R → Finset X) (D : Finset (Finset X))
    (hu : Valid u L R) (hμ : ∀ H, 0 ≤ μ H) (ht : Tail μ (2*u.J) b κ) (hk : 0 ≤ κ)
    (hi : ∀ H ∈ I, Spans H u.ρ b)
    (hs : ∀ H ∈ I, safe (incid A Z) H (S H))
    (hh : ∀ H ∈ I, Spread A Z (S H) u.ρ u.η u.β) :
    u.π^u.v * mass μ (exceptional D S u I) ≤ D.card*(2*κ) := by
  let G := fun W => I.filter fun H => strong u (S H) W
  have h : exceptional D S u I ⊆ D.biUnion G := by
    intro H hH
    obtain ⟨hH,W,hw,h'⟩ := mem_filter.mp hH
    exact mem_biUnion.mpr ⟨W,hw,mem_filter.mpr ⟨hH,h'⟩⟩
  have hs' (W : Finset X) (_ : W ∈ D) : mass μ (G W) ≤ 2*κ/u.π^u.v := by
    apply (le_div_iff₀ (pow_pos hu.π _)).mpr
    rw [mul_comm]
    exact single A Z S W hu hμ ht hk (fun H he => hi H (mem_filter.mp he).1)
      (fun H he => hs H (mem_filter.mp he).1)
      (fun H he => hh H (mem_filter.mp he).1) (fun _ he => (mem_filter.mp he).2)
  rw [mul_comm,← le_div_iff₀ (pow_pos hu.π _),mul_div_assoc]
  exact mass_cover hμ D G h hs'

theorem avoid (A : X → Finset L) (Z : X → Finset R)
    (S : Matrix L R → Finset X) (D : Finset (Finset X))
    (hu : Valid u L R) (hμ : ∀ H, 0 ≤ μ H) (ht : Tail μ (2*u.J) b κ) (hk : 0 ≤ κ)
    (hi : ∀ H ∈ I, Spans H u.ρ b)
    (hs : ∀ H ∈ I, safe (incid A Z) H (S H))
    (hh : ∀ H ∈ I, Spread A Z (S H) u.ρ u.η u.β)
    (gap : D.card*(2*κ) < u.π^u.v * mass μ I) :
    ∃ H ∈ I, ∀ W ∈ D, ¬strong u (S H) W := by
  by_contra! hn
  have he : I ⊆ exceptional D S u I := fun H hH => mem_filter.mpr ⟨hH,hn H hH⟩
  exact gap.not_ge ((mul_le_mul_of_nonneg_left (mass_mono hμ he) (pow_nonneg hu.π.le _)).trans
    (many A Z S D hu hμ ht hk hi hs hh))

end
end Robust
