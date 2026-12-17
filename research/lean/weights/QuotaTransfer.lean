import QuotaPull

/-!
# Composition for disjoint groups with possibly dependent local labels
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}
variable {area : J → Finset V} {C : Graph J}

structure Representation (H : Graph V) (W : Finset V) (Outer : Graph J)
    (keys : Finset I) (pool : I → Finset V) (tags : I → Finset J)
    (emit : I → Finset V → Finset J) (area : J → Finset V)
    (ρ : J → Graph V) (cost : J → ℝ) (d : ℕ) (q p T : ℝ) : Prop where
  dis : Apart pool
  dis' : Apart tags
  ground : keys.biUnion pool = W
  rank : ranked Outer (keys.biUnion tags) d
  once : ∀ i ∈ keys, Once Outer (tags i)
  valid : ∀ X ⊆ W, Legal H X → Legal Outer (readout keys pool emit X)
  price : Rewrite H Outer q cost area ρ
  pos : ∀ v ∈ keys.biUnion tags, 0 < cost v
  good : ∀ i ∈ keys, Coupled (pool i) (emit i) (tags i) cost p T

theorem Representation.apply (rep : Representation H W Outer keys pool tags emit area ρ cost d q p T)
    (hp : 0 ≤ p) (hT : 0 < T) (hq : 0 ≤ q) (hL : 1 ≤ L)
    (hd : 64*d*L^2 ≤ T) :
    ∃ G, Covers G H ∧
      law W p (okay H) ≤ Real.exp (-((1-1/(4*L))*T*bill q G)) := by
  have h := replace_all rep.dis rep.dis' hp hT.le rep.pos rep.good rep.once ∅
  simp only [union_empty,rep.ground] at h
  obtain ⟨C,hc,hu⟩ := estimate rep.rank rep.pos hL hT hd
  obtain ⟨G,hg,hb⟩ := pull hq rep.price hc
  have hl : 0 ≤ 1-1/(4*L) := by
    rw [sub_nonneg,div_le_iff₀ (by linarith)];linarith
  refine ⟨G,hg,le_trans ?_ (h.trans (hu.trans (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hb (mul_nonneg hl hT.le))))))⟩
  apply law_mono hp
  intro X hx
  by_cases hh : Legal H X
  · rw [okay,okay,if_pos hh,if_pos (rep.valid _ hx hh)]
  · rw [okay,if_neg hh,okay];split <;> norm_num

end
end Flagship.Containers.Routing.Profile
