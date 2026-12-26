import SplitHalves
import EdgeEquality

/-!
# Every edge through one unit side meets the opposite side
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

theorem Family.parts (h : Family W w f (m+1)) (hw : ∀ v, 0 < w v)
    (hh : J.card = 2^(m+1)) :
    ∃ P Q S D, Half W w f m P S D ∧ Half W w f m Q D S ∧ P ⊆ J ∧ Q ⊆ J := by
  obtain ⟨P,Q,hp,hq,hd,he⟩ := h.full hh
  have hn := card_union_of_disjoint hd
  rw [he,hh,pow_succ] at hn
  have ha := (h.at_half hp).1
  have hb := (h.at_half hq).1
  have h₁ : P.card = 2^m := by omega
  have h₂ : Q.card = 2^m := by omega
  refine ⟨P,Q,core W f P,core W f Q,⟨h₁,rfl,h.tight hp h₁,?_⟩,
    ⟨h₂,rfl,h.tight hq h₂,?_⟩,hp.sub.1,hq.sub.1⟩
  · exact fun i hi => h.absent hw hq h₂ (hp.sub.1 hi) (fun hh => disjoint_left.mp hd hi hh)
  exact fun i hi => h.absent hw hp h₁ (hq.sub.1 hi) (fun hh => disjoint_left.mp hd hh hi)

theorem Half.partner (hp : Half W w f m P S D) (hr : ranked H W 2)
    (ho : ∀ i, Pure H W w T (f i)) (he : E ∈ H) (hv : v₀ ∈ E) (hd : v₀ ∈ D) :
    ∃ u ∈ S, u ≠ v₀ ∧ E = {v₀,u} := by
  obtain ⟨i,hi⟩ := hp.ne
  obtain ⟨u,hu,hu'⟩ := touches.mp (ho i).2.2 E he
  have hn : u ≠ v₀ := fun h => disjoint_left.mp (hp.skip i hi) hd (h ▸ hu')
  have heq : E = {v₀,u} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.mpr hu))
    rw [card_pair hn.symm]
    exact (hr E he).2.2
  refine ⟨u,?_,hn,heq⟩
  rw [←hp.shared]
  refine mem_core.mpr ⟨(hr E he).2.1 hu,fun j hj => ?_⟩
  obtain ⟨z,hz,hz'⟩ := touches.mp (ho j).2.2 E he
  rw [heq] at hz
  rcases mem_insert.mp hz with hz|hz
  · exact False.elim (disjoint_left.mp (hp.skip j hj) hd (hz ▸ hz'))
  rwa [←mem_singleton.mp hz]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
