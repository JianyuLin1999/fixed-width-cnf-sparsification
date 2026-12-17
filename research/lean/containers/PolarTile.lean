import PolarSplit

/-!
# Feasible intervals obey a coordinate compression inequality
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

variable {P : Finset V}

theorem red_to_blue (h : test A L P X (insert v R)) :
    test A L (insert v P) X (insert v R) ∨ test A L (insert v P) (insert v X) R := by
  obtain ⟨E,hm,hf,hl⟩ := h
  by_cases hv : v ∈ E
  · right
    have hs : insert v X ∪ E = X ∪ E := by rw [insert_union,insert_eq_of_mem (mem_union_right _ hv)]
    refine ⟨E,hm,?_,by rwa [hs]⟩
    intro w hw
    by_cases h : w = v
    · simp [h]
    · simpa [h] using hf w hw
  · left
    exact ⟨E,hm,fun w hw => by
      have h : w ≠ v := fun he => hv (he ▸ hw)
      simpa [h] using hf w hw,hl⟩

theorem both_weights {A B C D : Prop} (h : A → C ∧ D) (h' : B → C ∨ D)
    (hq : 0 ≤ q) (hp : q ≤ p) :
    p*bit A + q*bit B ≤ p*bit C + q*bit D := by
  unfold bit
  by_cases ha : A
  · obtain ⟨hc,hd⟩ := h ha
    by_cases hb : B <;> simp [ha,hb,hc,hd,hq]
  · by_cases hb : B
    · rcases h' hb with hc|hd
      · by_cases hd : D <;> simp [ha,hb,hc,hd] <;> linarith
      · by_cases hc : C <;> simp [ha,hb,hc,hd]
        linarith
    · by_cases hc : C <;> by_cases hd : D <;> simp [ha,hb,hc,hd] <;> linarith

theorem tile (hd : Down L) (hx : v ∉ X) (hy : v ∉ R) (hp : v ∉ P) (hq : 0 ≤ q) (hm : q ≤ p) :
    bit (test A L P X R) + q*bit (test A L P X (insert v R)) +
        p*(bit (test A L P (insert v X) R) + q * bit (test A L P (insert v X) (insert v R))) ≤
    bit (test A L (insert v P) X R) + q*bit (test A L (insert v P) X (insert v R)) +
        p*(bit (test A L (insert v P) (insert v X) R) +
          q * bit (test A L (insert v P) (insert v X) (insert v R))) := by
  have hb := both_weights (A := test A L P (insert v X) R) (B := test A L P X (insert v R))
    (C := test A L (insert v P) (insert v X) R) (D := test A L (insert v P) X (insert v R))
    (fun h => ⟨(blue_to_red hd h hy hp).1,(blue_to_red hd h hy hp).2.1⟩)
    (fun h => (red_to_blue h).symm) hq hm
  rw [same_bit (show v ∈ X ↔ v ∈ R by simp [hx,hy]),
    same_bit (show v ∈ insert v X ↔ v ∈ insert v R by simp)]
  linarith only [hb]

end Shadow

end
end Flagship.Containers.Routing
