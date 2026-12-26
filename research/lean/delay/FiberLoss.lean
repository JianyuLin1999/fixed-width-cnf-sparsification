import FiberGate

/-!
# Entropy savings at the two thinned reference rates
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def loss (B : Finset V) (K : Graph V) (y : ℝ) := -log (Vertex.mass B (Vertex.ray y) K)

theorem loss_nn (hk : IdealOn B K) (hy : 0 < y) (hy' : y < 1) :
    0 ≤ loss B K y := by
  have h₀ := strict_ray (V:=V) hy
  have h₁ := ray_lt (V:=V) hy'
  apply neg_nonneg.mpr
  apply log_nonpos (Vertex.mass_pos hk h₀ h₁).le
  apply Vertex.avg_mono h₀.le h₁.le
  intro X _
  unfold Erasure.mark
  split <;> norm_num

theorem upper {a : V → ℝ} (ht : Vertex.Room a a) (hg : IdealOn W G)
    (hk : IdealOn W K) (hs : G ⊆ K) :
    Vertex.action W a a G (Vertex.ordinary W a G) ≤
      -log (Vertex.mass W a G) + 2*log (Vertex.mass W (a*Vertex.eighth) K) + 2*log (Vertex.mass W (a/16) K) := by
  obtain ⟨hf,hi⟩ := Vertex.conditioned hg ht.hp ht.lt
  have hi' : Inside W K (Vertex.ordinary W a G) := fun X hx hm => hs (hi X hx hm)
  have hb := Vertex.ent_inside (hf.proj Vertex.e_pos Vertex.e_lt) hk (inside_proj hk hf hi' Vertex.e_lt)
  have hc := log_le_log (Vertex.mass_pos hg ht.ref_pos ht.ref_lt) (Vertex.mass_le ht.ref_pos ht.ref_lt hs)
  rw [Vertex.action,Vertex.ent_ordinary hg ht.hp ht.lt]
  linarith only [hb,hc]

theorem bound_conditional (hd : Disjoint B A) (hk : IdealOn B K)
    (hy : 0 < y) (hy' : y < 1)
    (hf : ∀ Y ∈ K, exp (-M) ≤ chance A p H Y) (m : ℕ) :
    -log (Vertex.mass (book A B m) (rate A p y) (safe A B m H K)) ≤
      loss B K y + m*M := by
  have h₀ := strict_ray (V:=V) hy
  have h₁ := ray_lt (V:=V) hy'
  have hc := Vertex.mass_pos hk h₀ h₁
  have he : Vertex.mass B (Vertex.ray y) K * exp (-M)^m ≤
      Vertex.mass (book A B m) (rate A p y) (safe A B m H K) := by
    rw [safe_mass hd,Vertex.mass,←Vertex.avg_mul]
    apply Vertex.avg_le h₀.le h₁.le
    intro Y _
    by_cases hv : Y ∈ K
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le (hf Y hv) _)
        (Erasure.mark_nn K Y)
    simp [Erasure.mark,hv]
  have ha := log_le_log (by positivity) he
  rw [log_mul hc.ne' (by positivity),log_pow,log_exp] at ha
  unfold loss
  linarith only [ha]

theorem bill_upper (hd : Disjoint B A) (hk : IdealOn B K) (hr : ranked H (A ∪ B) r)
    (ht : Vertex.Room (rate A p y) (rate A p y)) (hy : 0 < y) (hy' : y < 1)
    (hf : ∀ Y ∈ K, exp (-M) ≤ chance A p H Y) (m : ℕ) :
    Vertex.action (book A B m) (rate A p y) (rate A p y) (safe A B m H K)
        (Vertex.ordinary (book A B m) (rate A p y) (safe A B m H K)) ≤
      loss B K y + m*M - 2*loss B K (y/8) - 2*loss B K (y/16) := by
  have hu := upper ht (safe_ideal hk hr m) (gate_ideal hk A m)
    (filter_subset _ _)
  have ha : rate A p y*Vertex.eighth = rate A (p/8) (y/8) := by
    funext z
    simp only [Pi.mul_apply,rate,split,Vertex.eighth,ray_apply]
    split <;> ring
  have hb : rate A p y/16 = rate A (p/16) (y/16) := by
    funext z
    change rate A p y z/16 = _
    unfold rate split
    split <;> rfl
  rw [ha,hb,gate_mass hd,gate_mass hd] at hu
  have hu' := bound_conditional hd hk hy hy' hf m
  unfold loss at *
  linarith only [hu,hu']

end
end Flagship.Containers.Routing.Fibers
