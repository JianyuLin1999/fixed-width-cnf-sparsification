import QuotaSignal

/-!
# Edge patterns invariant under exchanges within classes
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

def part (π : V → I) (W : Finset V) (o : I) := W.filter fun v => π v = o

structure Model (H : Graph V) (W : Finset V) (π : V → I) (d : ℕ) : Prop where
  based : Based H W
  few : ∀ E ∈ H, (E.image π).card ≤ d
  full : ∀ E ∈ H, ∀ X ⊆ W, (∀ o, (part π E o).card ≤ (part π X o).card) → ¬Legal H X

omit [DecidableEq V] in
theorem part_mono (h : E ⊆ W) (π : V → I) (o : I) :
    part π E o ⊆ part π W o :=
  filter_subset_filter _ h

omit [DecidableEq V] in
theorem part_filled : (part π E o).Nonempty ↔ o ∈ E.image π := by
  simp [part,Finset.Nonempty]

omit [DecidableEq V] in
theorem part_dis (π : V → I) (W : Finset V) : Apart (part π W) := by
  intro i j hij
  refine disjoint_left.mpr fun v hv hv' => hij ?_
  exact (mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2

theorem part_all (π : V → I) (W : Finset V) :
    (W.image π).biUnion (part π W) = W := by
  ext v
  refine ⟨fun h => ?_,fun h => mem_biUnion.mpr
    ⟨π v,mem_image_of_mem _ h,mem_filter.mpr ⟨h,rfl⟩⟩⟩
  obtain ⟨o,_,hv⟩ := mem_biUnion.mp h
  exact (mem_filter.mp hv).1

theorem part_inter (hx : X ⊆ W) (π : V → I) (o : I) :
    X ∩ part π W o = part π X o := by
  ext v
  simp only [part,mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx h.1,h.2⟩⟩

theorem small_cut (hL : 1 ≤ L) (hq : 0 < q) (h : 1024*L^3*q ≤ 1) (hn : 0 < n) :
    cutAt L q n ≤ n := by
  have hl : 0 < L := by linarith
  have hj : 64*L < 1024 * L^3 := by
    nlinarith [show L ≤ L^3 from le_self_pow₀ hL (by decide)]
  have ht : 64*L*q < 1 := (mul_lt_mul_of_pos_right hj hq).trans_le h
  apply Nat.succ_le_of_lt
  refine (Nat.floor_lt (by positivity)).mpr ?_
  rw [←mul_assoc]
  simpa using mul_lt_mul_of_pos_right ht (show 0 < (n:ℝ) by positivity)

end
end Flagship.Containers.Routing.Profile
