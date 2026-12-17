import ConfidenceSum

/-!
# Two copies preserve every rank and double the cover budget
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {ι : Type*} [DecidableEq ι] {e : V ↪ ι} {z₀ : ι → ℝ} {R : Graph ι}

omit [DecidableEq V] in
theorem rename_probability (e : V ↪ ι) (he : ∀ v, z₀ (e v) = w v)
    (W : Finset V) (H : Graph V) (t : ℝ) :
    survive (renamed e H) (W.map e) z₀ t = survive H W w t := by
  rw [survive,survive,rename_law e he]
  apply Profile.same _ w t
  intro X _
  have hh : Legal (renamed e H) (X.map e) ↔ Legal H X := by
    simp [Legal,renamed,map_subset_map]
  simp only [okay,hh]

set_option maxHeartbeats 500000 in
theorem two_copies (hw : ∀ v, 0 < w v) (hr : ranked H W k) (hc : Costly H w T) (t : ℝ) :
    ∃ (K : Graph (Bool × V)) (U : Finset (Bool × V)) (w' : Bool × V → ℝ),
      (∀ v, 0 < w' v) ∧ ranked K U k ∧ Costly K w' (T+T) ∧
      survive K U w' t = (survive H W w t)^2 := by
  let e := Embedding.sectR false V
  let f := Embedding.sectR true V
  let u : Bool × V → ℝ := fun v => w v.2
  have h₀ : ∀ v, 0 < u v := fun _ => hw _
  have he : ∀ v, u (e v) = w v := fun _ => rfl
  have hf : ∀ v, u (f v) = w v := fun _ => rfl
  have hd : Disjoint (W.map e) (W.map f) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨v,_,rfl⟩ := mem_map.mp hx
    obtain ⟨y,_,hy⟩ := mem_map.mp hy
    cases hy
  have hp := rename_rank hr e
  have hq := rename_rank hr f
  refine ⟨_,_,_,h₀,disjoint_rank hp hq,
    disjoint_cost hp.base hq.base hd (rename_cost hc he h₀ hr.base)
      (rename_cost hc hf h₀ hr.base) h₀,?_⟩
  rw [disjoint_law hp.base hq.base hd,rename_probability e he,rename_probability f hf,pow_two]

end
end Flagship.Containers.Routing.Precision
