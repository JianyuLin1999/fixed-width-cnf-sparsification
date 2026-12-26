import SplitFiniteKernel
import SplitGridIndependent

/-!
# Replacing a grid weight by finitely many unit copies
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

def copies (b : V → ℕ) (S : Finset V) :=
  S.biUnion fun v => ({v} : Finset V) ×ˢ range (b v)

@[simp] theorem mem_copies {b : V → ℕ} {x : V × ℕ} :
    x ∈ copies b S ↔ x.1 ∈ S ∧ x.2 < b x.1 := by
  simp only [copies,mem_biUnion,mem_product,mem_singleton,mem_range]
  simp

theorem copies_cost {b : V → ℕ} (hb : ∀ v, (k:ℝ)*w v = b v) (S : Finset V) :
    ((copies b S).card:ℝ) = k * mass w S := by
  rw [copies,card_biUnion]
  · simp [mass,mul_sum,hb]
  intro u _ v _ huv
  refine disjoint_left.mpr ?_
  intro x hx hy
  have he := mem_singleton.mp (mem_product.mp hx).1
  have he' := mem_singleton.mp (mem_product.mp hy).1
  exact huv (he.symm.trans he')

/-- A labelling of a genuine initial segment, counting every subset exactly. -/
theorem OnGrid.uniformize (g : OnGrid w k) (U : Finset V) :
    ∃ N : ℕ, (N:ℝ) = k * mass w U ∧
      ∃ p : Fin N → V, (∀ a, p a ∈ U) ∧
        ∀ S ⊆ U, ((univ.filter fun a => p a ∈ S).card:ℝ) = k * mass w S := by
  choose b hb using g
  let H := copies b U
  let e : Fin H.card ≃ ↥H := (equivFin H).symm
  let p (a : Fin H.card) := (e a).val.1
  refine ⟨H.card,copies_cost hb _,p,fun a => (mem_copies.mp (e a).property).1,?_⟩
  intro S hs
  suffices (univ.filter fun a => p a ∈ S).card = (copies b S).card by
    rw [this,copies_cost hb S]
  refine card_bij (fun a _ => (e a).val) ?_ ?_ ?_
  · intro a ha
    exact mem_copies.mpr ⟨(mem_filter.mp ha).2,(mem_copies.mp (e a).property).2⟩
  · intro a _ c _ he
    exact e.injective (Subtype.ext he)
  intro x hx
  obtain ⟨hu,hl⟩ := mem_copies.mp hx
  have hh : x ∈ H := mem_copies.mpr ⟨hs hu,hl⟩
  let y : ↥H := ⟨x,hh⟩
  refine ⟨e.symm y,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · unfold p
    rw [e.apply_symm_apply]
    exact hu
  rw [e.apply_symm_apply]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
