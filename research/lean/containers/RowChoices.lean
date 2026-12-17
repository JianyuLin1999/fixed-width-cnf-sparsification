import RowDomination

/-!
# Restriction of a designation to a transversal through the clone classes
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {L : Finset (V × Fin m)} {T : Graph (V × Fin m)}
  {J : V → Graph V} {K : V × Fin m → Graph (V × Fin m)}
  {t₀ : V → Fin m} {z : V × Fin m}

def chooseRow (H : Graph V) (K : V × Fin m → Graph (V × Fin m))
    (t : V → Fin m) (v : V) :=
  H.filter fun E => v ∈ E ∧ copy E t ∈ K (v,t v)

omit [DecidableEq V] in
theorem fired_le (h : ¬Legal H X → ¬Legal G Z) : fired H X ≤ fired G Z := by
  by_cases ht : Legal H X
  · by_cases hu : Legal G Z <;> simp [fired,okay,ht,hu]
  · simp [fired,okay,ht,h ht]

theorem select_row [Fintype V] (hk : Points (W ×ˢ univ) (blow H m) K)
    (t : V → Fin m) : Points W H (chooseRow H K t) := by
  refine ⟨?_,fun v _ E he => ⟨(mem_filter.mp he).2.1,(mem_filter.mp he).1⟩⟩
  intro E he
  obtain ⟨⟨v,i⟩,hv,hi⟩ := hk.1 _ (in_blow.mpr ⟨E,he,t,rfl⟩)
  have hh : v ∈ E ∧ t v = i := in_copy.mp (hk.2 (v,i) hv _ hi).1
  exact ⟨v,(mem_product.mp hv).1,
    mem_filter.mpr ⟨he,hh.1,by rwa [hh.2]⟩⟩

theorem replace_choice (H : Graph V) (K : V × Fin m → Graph (V × Fin m))
    (t : V → Fin m) (v : V) (i : Fin m) (X : Finset V) :
    fired (chooseRow H K (Function.update t v i) v) (insert v X) ≤
    fired (K (v,i)) (insert (v,i) (copy X t)) := by
  unfold fired
  by_cases hl : Legal (chooseRow H K (Function.update t v i) v) (insert v X)
  · simp only [okay,if_pos hl]
    split <;> norm_num
  · have hn : ¬Legal (K (v,i)) (insert (v,i) (copy X t)) := by
      intro h
      unfold Legal at hl
      push Not at hl
      obtain ⟨E,he,hs⟩ := hl
      have hm := (mem_filter.mp he).2.2
      rw [Function.update_self] at hm
      apply h _ hm
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      by_cases heq : w = v
      · simp [heq]
      · rw [Function.update_of_ne heq]
        exact mem_insert_of_mem (mem_image.mpr
          ⟨w,(mem_insert.mp (hs hw)).resolve_left heq,rfl⟩)
    simp [okay,hl,hn]

end
end Flagship.Containers.Routing
