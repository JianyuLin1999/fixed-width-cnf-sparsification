import SplitMatch
import SplitCount

/-!
# The cost of a row crossing a larger one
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

theorem Family.price_drop (h : Family W w f T) (hp : RowAt f J P) :
    left W w f T P ≤ left W w f T J - 1 := left_drop hp (h.gain hp)

theorem Match.cross (p : Match f J P Q) (hr : RowAt f J R₀) (hd : Disjoint P R₀)
    (hi : i ∈ R₀) (hi' : i ∉ Q) (hn : (Q ∩ R₀).Nonempty) :
    RowAt f Q (Q ∩ R₀) := by
  obtain ⟨v,hv⟩ := hr.witness
  have hh : ¬ Q ⊆ R₀ := by
    intro hs
    have he := eq_of_subset_of_card_le hs (p.largest _ hr hd)
    exact hi' (he.symm ▸ hi)
  refine ⟨⟨inter_subset_left,fun hs => hh fun _ hk => (mem_inter.mp (hs hk)).2⟩,hn,v,?_⟩
  rw [←hv]
  ext j
  simp only [mem_omissions,mem_inter]
  exact ⟨fun ⟨a,b⟩ => ⟨a,p.second.sub.1 a,b⟩,fun ⟨a,_,b⟩ => ⟨a,b⟩⟩

theorem Family.sides (h : Family W w f T) (p : Match f J P Q) :
    (J.card : ℝ) ≤ P.card + extra W w f J P * Q.card :=
  h.cover p.first fun R hr hd => by exact_mod_cast p.largest R hr hd

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
