import Mathlib

open PowerSeries

/-- False denotes A and true denotes B; the two remaining coordinates are integers. -/
abbrev SloaneA329512.Vertex := Bool × ℤ × ℤ

private def SloaneA329512.edge (i j a b : ℤ) : Prop :=
  (i = a ∧ j = b) ∨ (i = a + 1 ∧ j = b) ∨ (i = a ∧ j = b + 1)

/-- The honeycomb graph, with the three specified neighbours of every A vertex. -/
def SloaneA329512.honeycombGraph : SimpleGraph SloaneA329512.Vertex where
  Adj u v :=
    (u.1 = false ∧ v.1 = true ∧ SloaneA329512.edge u.2.1 u.2.2 v.2.1 v.2.2) ∨
    (v.1 = false ∧ u.1 = true ∧ SloaneA329512.edge v.2.1 v.2.2 u.2.1 u.2.2)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro ⟨b, i, j⟩ h; cases b <;> simp_all⟩

private def SloaneA329512.shift (n : ℕ) (k : ℤ) (v : SloaneA329512.Vertex) : SloaneA329512.Vertex :=
  (v.1, v.2.1 + (n : ℤ)*k, v.2.2 + (n : ℤ)*k)

private lemma SloaneA329512.shift_zero (n : ℕ) (v : SloaneA329512.Vertex) : SloaneA329512.shift n 0 v = v := by
  rcases v with ⟨c, i, j⟩; simp [SloaneA329512.shift]

private lemma SloaneA329512.shift_add (n : ℕ) (k l : ℤ) (v : SloaneA329512.Vertex) :
    SloaneA329512.shift n l (SloaneA329512.shift n k v) = SloaneA329512.shift n (k+l) v := by
  simp [SloaneA329512.shift, mul_add, add_assoc]

/-- Two vertices are identified precisely by an integral power of the diagonal translation. -/
def SloaneA329512.translationSetoid (n : ℕ) : Setoid SloaneA329512.Vertex where
  r u v := ∃ k : ℤ, SloaneA329512.shift n k u = v
  iseqv := ⟨fun u => ⟨0, SloaneA329512.shift_zero n u⟩, by
    rintro u v ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    rw [SloaneA329512.shift_add]; simpa using SloaneA329512.shift_zero n u, by
    rintro u v w ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k+l, (SloaneA329512.shift_add n k l u).symm⟩⟩

/-- The vertex quotient by translation through (n,n). -/
abbrev SloaneA329512.Cylinder (n : ℕ) := Quotient (SloaneA329512.translationSetoid n)

/-- The literal simple-graph quotient: an edge exists when adjacent representatives exist. -/
noncomputable def SloaneA329512.cylinderGraph (n : ℕ) : SimpleGraph (SloaneA329512.Cylinder n) :=
  SloaneA329512.honeycombGraph.map (Quotient.mk (SloaneA329512.translationSetoid n))

/-- The specified center of the cylinder. -/
def SloaneA329512.origin (n : ℕ) : SloaneA329512.Cylinder n := Quotient.mk _ (false, 0, 0)

/-- The cardinality of the set at genuine shortest-path distance m. -/
noncomputable def SloaneA329512.c (n m : ℕ) : ℕ := Nat.card {v : SloaneA329512.Cylinder n // (SloaneA329512.cylinderGraph n).dist (SloaneA329512.origin n) v = m}

/-- The generating function for every positive width parameter, with denominators cleared. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (1 - X)^2 * (PowerSeries.mk fun m => (SloaneA329512.c n m : ℤ)) =
      (1 - X) * (1 + 2*X - C ((n : ℤ)-2)*X^(2*n) - C ((n : ℤ)-1)*X^(2*n+1)) +
        3*X^2*(1 - X^(2*n-2))
