import LiftCosts

/-!
# The occurring-input model with projected pieces and a polynomial cover prefactor
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ : ℝ} {γ : ℝ → ℝ}
variable {V V' : Piece n b} {full : Bool}
variable {P : Resource} {Q : Cost}

/-- Worst-case cost for exact unions of projections. The denominator n
counts input variables. A piece may introduce at most γ(ε)n bits. -/
def FeasibleAt (full : Bool) (Q : Cost) (γ : ℝ → ℝ) (ε C : ℝ) : Prop :=
  0 ≤ C ∧ ∃ (A : ℝ) (d n₀ : ℕ), 0 < A ∧ ∀ n : ℕ, n₀ ≤ n →
    ∀ F : CNF n, width 2 F → Occurring F →
    ∃ (l : ℕ) (a₀ : Fin l → ℕ) (V : ∀ i, Piece n (a₀ i)),
      (l:ℝ) ≤ A*(1+(n:ℝ))^d * (2:ℝ)^(ε*n) ∧
      Tuned.projections a₀ V = sol F ∧ ∀ i, (a₀ i:ℝ) ≤ γ ε*n ∧
        Projected.Width (V i) 2 ∧ Q n (a₀ i) (bill full (V i)) C

theorem Fits.offer (hq : Fits full Q P) (hg : 0 ≤ γ ε) (hp : Possible P ε C) :
    FeasibleAt full Q γ ε C := by
  obtain ⟨hc,A,d,n₀,ha,h⟩ := hp
  refine ⟨hc,A,d,n₀,ha,?_⟩
  intro n hn F hw ho
  obtain ⟨l,G,hl,he,hb⟩ := h n hn F hw ho
  refine ⟨l,fun _ => 0,fun i => plain 0 (G i),hl,?_,fun i => ⟨by simp; positivity,
    plain_width (hb i).1,?_⟩⟩
  · rw [← he]
    ext x
    simp [Tuned.projections,covered,plain_proj]
  rw [bill_plain]
  exact hq.upper (hb i).2

theorem Fits.dominates (hq : Fits full Q P) (hh : Hard ε (γ ε) x α)
    (ha : FeasibleAt full Q γ ε C) :
    ∃ n : ℕ, 0 < n ∧ ∃ F G : CNF n, positiveInput 2 F ∧
      Dominates F G ε x α ∧ P n G C := by
  obtain ⟨_,A,d,n₀,hA,h⟩ := ha
  obtain ⟨h₀,hh₀,F,μ,hf,hp⟩ := hh
  obtain ⟨m,hm,hn,ht⟩ := ((hp _ (prefactor hA d) 1 zero_lt_one).and
    ((sizes hh₀).eventually ((eventually_ge_atTop n₀).and (eventually_gt_atTop 0)))).exists
  obtain ⟨hpos,hfull⟩ := hf m
  obtain ⟨l,a₀,V,hl,hs,hv⟩ := h _ hn (F m) (fun _ hc => (hpos.1 _ hc).1.le) (used hpos)
  obtain ⟨i,hi⟩ := hm V hl (fun i => (hv i).1) (fun i => (hv i).2.1)
    hs.subset (by rw [hs,hfull])
  exact ⟨_,ht,_,_,hpos,hi,hq.lower (hv i).2.2⟩

theorem Fits.force (hq : Fits full Q P) (hh : Hard ε (γ ε) x α)
    (hx : x ≤ 1) (hu : α < 1) (ha : FeasibleAt full Q γ ε C) :
    ∃ n : ℕ, 0 < n ∧ ∃ F G : CNF n, positiveInput 2 F ∧
      Witness F G ((1-α)*x*(1-x)*scale ε/2) ((1-α)*x*scale ε) ∧ P n G C := by
  obtain ⟨n,hn,F,G,hf,hd,hp⟩ := hq.dominates hh ha
  exact ⟨n,hn,F,G,hf,witnessed hd hu hx,hp⟩

end
end Flagship.Binary.Lift
