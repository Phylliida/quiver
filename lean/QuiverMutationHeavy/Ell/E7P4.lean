import QuiverMutationHeavy.Ell.E7T

/-! Certificate checks, type `E7^(1,1)`, representatives 100–124 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e7Ct_100 : Fin 9 → Mat 9 := ![e7C_47, e7C_43, e7C_111, e7C_68, e7C_193, e7C_195, e7C_40, e7C_191, e7C_72]
def e7Kt_100 : Fin 9 → Fin 9 → ℕ := ![e7K_47, e7K_43, e7K_111, e7K_68, e7K_193, e7K_195, e7K_40, e7K_191, e7K_72]
theorem e7ok_100 : CheckData e7C_100 e7K_100 e7P_100 e7G_100 e7Ct_100 e7Kt_100 e7Q_100 e7H_100 := by
  decide +kernel
theorem e7ca_100 : e7cert.CheckAt ⟨100, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_100
def e7Ct_101 : Fin 9 → Mat 9 := ![e7C_41, e7C_118, e7C_118, e7C_41, e7C_41, e7C_196, e7C_197, e7C_181, e7C_41]
def e7Kt_101 : Fin 9 → Fin 9 → ℕ := ![e7K_41, e7K_118, e7K_118, e7K_41, e7K_41, e7K_196, e7K_197, e7K_181, e7K_41]
theorem e7ok_101 : CheckData e7C_101 e7K_101 e7P_101 e7G_101 e7Ct_101 e7Kt_101 e7Q_101 e7H_101 := by
  decide +kernel
theorem e7ca_101 : e7cert.CheckAt ⟨101, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_101
def e7Ct_102 : Fin 9 → Mat 9 := ![e7C_198, e7C_192, e7C_117, e7C_44, e7C_42, e7C_41, e7C_199, e7C_163, e7C_200]
def e7Kt_102 : Fin 9 → Fin 9 → ℕ := ![e7K_198, e7K_192, e7K_117, e7K_44, e7K_42, e7K_41, e7K_199, e7K_163, e7K_200]
theorem e7ok_102 : CheckData e7C_102 e7K_102 e7P_102 e7G_102 e7Ct_102 e7Kt_102 e7Q_102 e7H_102 := by
  decide +kernel
theorem e7ca_102 : e7cert.CheckAt ⟨102, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_102
def e7Ct_103 : Fin 9 → Mat 9 := ![e7C_197, e7C_193, e7C_108, e7C_45, e7C_43, e7C_201, e7C_41, e7C_187, e7C_197]
def e7Kt_103 : Fin 9 → Fin 9 → ℕ := ![e7K_197, e7K_193, e7K_108, e7K_45, e7K_43, e7K_201, e7K_41, e7K_187, e7K_197]
theorem e7ok_103 : CheckData e7C_103 e7K_103 e7P_103 e7G_103 e7Ct_103 e7Kt_103 e7Q_103 e7H_103 := by
  decide +kernel
theorem e7ca_103 : e7cert.CheckAt ⟨103, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_103
def e7Ct_104 : Fin 9 → Mat 9 := ![e7C_42, e7C_121, e7C_202, e7C_109, e7C_203, e7C_42, e7C_204, e7C_175, e7C_109]
def e7Kt_104 : Fin 9 → Fin 9 → ℕ := ![e7K_42, e7K_121, e7K_202, e7K_109, e7K_203, e7K_42, e7K_204, e7K_175, e7K_109]
theorem e7ok_104 : CheckData e7C_104 e7K_104 e7P_104 e7G_104 e7Ct_104 e7Kt_104 e7Q_104 e7H_104 := by
  decide +kernel
theorem e7ca_104 : e7cert.CheckAt ⟨104, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_104
def e7Ct_105 : Fin 9 → Mat 9 := ![e7C_204, e7C_194, e7C_120, e7C_47, e7C_199, e7C_106, e7C_42, e7C_205, e7C_206]
def e7Kt_105 : Fin 9 → Fin 9 → ℕ := ![e7K_204, e7K_194, e7K_120, e7K_47, e7K_199, e7K_106, e7K_42, e7K_205, e7K_206]
theorem e7ok_105 : CheckData e7C_105 e7K_105 e7P_105 e7G_105 e7Ct_105 e7Kt_105 e7Q_105 e7H_105 := by
  decide +kernel
theorem e7ca_105 : e7cert.CheckAt ⟨105, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_105
def e7Ct_106 : Fin 9 → Mat 9 := ![e7C_207, e7C_195, e7C_105, e7C_43, e7C_201, e7C_43, e7C_105, e7C_195, e7C_207]
def e7Kt_106 : Fin 9 → Fin 9 → ℕ := ![e7K_207, e7K_195, e7K_105, e7K_43, e7K_201, e7K_43, e7K_105, e7K_195, e7K_207]
theorem e7ok_106 : CheckData e7C_106 e7K_106 e7P_106 e7G_106 e7Ct_106 e7Kt_106 e7Q_106 e7H_106 := by
  decide +kernel
theorem e7ca_106 : e7cert.CheckAt ⟨106, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_106
def e7Ct_107 : Fin 9 → Mat 9 := ![e7C_44, e7C_185, e7C_53, e7C_208, e7C_110, e7C_44, e7C_209, e7C_157, e7C_110]
def e7Kt_107 : Fin 9 → Fin 9 → ℕ := ![e7K_44, e7K_185, e7K_53, e7K_208, e7K_110, e7K_44, e7K_209, e7K_157, e7K_110]
theorem e7ok_107 : CheckData e7C_107 e7K_107 e7P_107 e7G_107 e7Ct_107 e7Kt_107 e7Q_107 e7H_107 := by
  decide +kernel
theorem e7ca_107 : e7cert.CheckAt ⟨107, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_107
def e7Ct_108 : Fin 9 → Mat 9 := ![e7C_209, e7C_186, e7C_51, e7C_199, e7C_47, e7C_103, e7C_44, e7C_210, e7C_211]
def e7Kt_108 : Fin 9 → Fin 9 → ℕ := ![e7K_209, e7K_186, e7K_51, e7K_199, e7K_47, e7K_103, e7K_44, e7K_210, e7K_211]
theorem e7ok_108 : CheckData e7C_108 e7K_108 e7P_108 e7G_108 e7Ct_108 e7Kt_108 e7Q_108 e7H_108 := by
  decide +kernel
theorem e7ca_108 : e7cert.CheckAt ⟨108, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_108
def e7Ct_109 : Fin 9 → Mat 9 := ![e7C_104, e7C_212, e7C_113, e7C_46, e7C_213, e7C_104, e7C_154, e7C_145, e7C_63]
def e7Kt_109 : Fin 9 → Fin 9 → ℕ := ![e7K_104, e7K_212, e7K_113, e7K_46, e7K_213, e7K_104, e7K_154, e7K_145, e7K_63]
theorem e7ok_109 : CheckData e7C_109 e7K_109 e7P_109 e7G_109 e7Ct_109 e7Kt_109 e7Q_109 e7H_109 := by
  decide +kernel
theorem e7ca_109 : e7cert.CheckAt ⟨109, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_109
def e7Ct_110 : Fin 9 → Mat 9 := ![e7C_107, e7C_189, e7C_48, e7C_213, e7C_46, e7C_107, e7C_149, e7C_141, e7C_58]
def e7Kt_110 : Fin 9 → Fin 9 → ℕ := ![e7K_107, e7K_189, e7K_48, e7K_213, e7K_46, e7K_107, e7K_149, e7K_141, e7K_58]
theorem e7ok_110 : CheckData e7C_110 e7K_110 e7P_110 e7G_110 e7Ct_110 e7Kt_110 e7Q_110 e7H_110 := by
  decide +kernel
theorem e7ca_110 : e7cert.CheckAt ⟨110, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_110
def e7Ct_111 : Fin 9 → Mat 9 := ![e7C_111, e7C_190, e7C_50, e7C_205, e7C_210, e7C_100, e7C_72, e7C_47, e7C_111]
def e7Kt_111 : Fin 9 → Fin 9 → ℕ := ![e7K_111, e7K_190, e7K_50, e7K_205, e7K_210, e7K_100, e7K_72, e7K_47, e7K_111]
theorem e7ok_111 : CheckData e7C_111 e7K_111 e7P_111 e7G_111 e7Ct_111 e7Kt_111 e7Q_111 e7H_111 := by
  decide +kernel
theorem e7ca_111 : e7cert.CheckAt ⟨111, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_111
def e7Ct_112 : Fin 9 → Mat 9 := ![e7C_214, e7C_140, e7C_148, e7C_215, e7C_49, e7C_48, e7C_216, e7C_184, e7C_57]
def e7Kt_112 : Fin 9 → Fin 9 → ℕ := ![e7K_214, e7K_140, e7K_148, e7K_215, e7K_49, e7K_48, e7K_216, e7K_184, e7K_57]
theorem e7ok_112 : CheckData e7C_112 e7K_112 e7P_112 e7G_112 e7Ct_112 e7Kt_112 e7Q_112 e7H_112 := by
  decide +kernel
theorem e7ca_112 : e7cert.CheckAt ⟨112, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_112
def e7Ct_113 : Fin 9 → Mat 9 := ![e7C_202, e7C_143, e7C_152, e7C_127, e7C_216, e7C_109, e7C_49, e7C_217, e7C_61]
def e7Kt_113 : Fin 9 → Fin 9 → ℕ := ![e7K_202, e7K_143, e7K_152, e7K_127, e7K_216, e7K_109, e7K_49, e7K_217, e7K_61]
theorem e7ok_113 : CheckData e7C_113 e7K_113 e7P_113 e7G_113 e7Ct_113 e7Kt_113 e7Q_113 e7H_113 := by
  decide +kernel
theorem e7ca_113 : e7cert.CheckAt ⟨113, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_113
def e7Ct_114 : Fin 9 → Mat 9 := ![e7C_218, e7C_51, e7C_70, e7C_98, e7C_50, e7C_219, e7C_210, e7C_179, e7C_218]
def e7Kt_114 : Fin 9 → Fin 9 → ℕ := ![e7K_218, e7K_51, e7K_70, e7K_98, e7K_50, e7K_219, e7K_210, e7K_179, e7K_218]
theorem e7ok_114 : CheckData e7C_114 e7K_114 e7P_114 e7G_114 e7Ct_114 e7Kt_114 e7Q_114 e7H_114 := by
  decide +kernel
theorem e7ca_114 : e7cert.CheckAt ⟨114, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_114
def e7Ct_115 : Fin 9 → Mat 9 := ![e7C_220, e7C_52, e7C_71, e7C_99, e7C_219, e7C_50, e7C_221, e7C_169, e7C_220]
def e7Kt_115 : Fin 9 → Fin 9 → ℕ := ![e7K_220, e7K_52, e7K_71, e7K_99, e7K_219, e7K_50, e7K_221, e7K_169, e7K_220]
theorem e7ok_115 : CheckData e7C_115 e7K_115 e7P_115 e7G_115 e7Ct_115 e7Kt_115 e7Q_115 e7H_115 := by
  decide +kernel
theorem e7ca_115 : e7cert.CheckAt ⟨115, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_115
def e7Ct_116 : Fin 9 → Mat 9 := ![e7C_51, e7C_218, e7C_53, e7C_118, e7C_70, e7C_222, e7C_209, e7C_178, e7C_147]
def e7Kt_116 : Fin 9 → Fin 9 → ℕ := ![e7K_51, e7K_218, e7K_53, e7K_118, e7K_70, e7K_222, e7K_209, e7K_178, e7K_147]
theorem e7ok_116 : CheckData e7C_116 e7K_116 e7P_116 e7G_116 e7Ct_116 e7Kt_116 e7Q_116 e7H_116 := by
  decide +kernel
theorem e7ca_116 : e7cert.CheckAt ⟨116, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_116
def e7Ct_117 : Fin 9 → Mat 9 := ![e7C_223, e7C_219, e7C_54, e7C_102, e7C_52, e7C_51, e7C_224, e7C_160, e7C_225]
def e7Kt_117 : Fin 9 → Fin 9 → ℕ := ![e7K_223, e7K_219, e7K_54, e7K_102, e7K_52, e7K_51, e7K_224, e7K_160, e7K_225]
theorem e7ok_117 : CheckData e7C_117 e7K_117 e7P_117 e7G_117 e7Ct_117 e7Kt_117 e7Q_117 e7H_117 := by
  decide +kernel
theorem e7ca_117 : e7cert.CheckAt ⟨117, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_117
def e7Ct_118 : Fin 9 → Mat 9 := ![e7C_147, e7C_226, e7C_116, e7C_101, e7C_98, e7C_227, e7C_211, e7C_180, e7C_51]
def e7Kt_118 : Fin 9 → Fin 9 → ℕ := ![e7K_147, e7K_226, e7K_116, e7K_101, e7K_98, e7K_227, e7K_211, e7K_180, e7K_51]
theorem e7ok_118 : CheckData e7C_118 e7K_118 e7P_118 e7G_118 e7Ct_118 e7Kt_118 e7Q_118 e7H_118 := by
  decide +kernel
theorem e7ca_118 : e7cert.CheckAt ⟨118, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_118
def e7Ct_119 : Fin 9 → Mat 9 := ![e7C_52, e7C_220, e7C_55, e7C_202, e7C_228, e7C_71, e7C_229, e7C_166, e7C_172]
def e7Kt_119 : Fin 9 → Fin 9 → ℕ := ![e7K_52, e7K_220, e7K_55, e7K_202, e7K_228, e7K_71, e7K_229, e7K_166, e7K_172]
theorem e7ok_119 : CheckData e7C_119 e7K_119 e7P_119 e7G_119 e7Ct_119 e7Kt_119 e7Q_119 e7H_119 := by
  decide +kernel
theorem e7ca_119 : e7cert.CheckAt ⟨119, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_119
def e7Ct_120 : Fin 9 → Mat 9 := ![e7C_229, e7C_221, e7C_52, e7C_105, e7C_224, e7C_105, e7C_52, e7C_221, e7C_230]
def e7Kt_120 : Fin 9 → Fin 9 → ℕ := ![e7K_229, e7K_221, e7K_52, e7K_105, e7K_224, e7K_105, e7K_52, e7K_221, e7K_230]
theorem e7ok_120 : CheckData e7C_120 e7K_120 e7P_120 e7G_120 e7Ct_120 e7Kt_120 e7Q_120 e7H_120 := by
  decide +kernel
theorem e7ca_120 : e7cert.CheckAt ⟨120, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_120
def e7Ct_121 : Fin 9 → Mat 9 := ![e7C_172, e7C_231, e7C_127, e7C_104, e7C_232, e7C_99, e7C_233, e7C_170, e7C_52]
def e7Kt_121 : Fin 9 → Fin 9 → ℕ := ![e7K_172, e7K_231, e7K_127, e7K_104, e7K_232, e7K_99, e7K_233, e7K_170, e7K_52]
theorem e7ok_121 : CheckData e7C_121 e7K_121 e7P_121 e7G_121 e7Ct_121 e7Kt_121 e7Q_121 e7H_121 := by
  decide +kernel
theorem e7ca_121 : e7cert.CheckAt ⟨121, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_121
def e7Ct_122 : Fin 9 → Mat 9 := ![e7C_123, e7C_156, e7C_222, e7C_124, e7C_214, e7C_53, e7C_234, e7C_177, e7C_215]
def e7Kt_122 : Fin 9 → Fin 9 → ℕ := ![e7K_123, e7K_156, e7K_222, e7K_124, e7K_214, e7K_53, e7K_234, e7K_177, e7K_215]
theorem e7ok_122 : CheckData e7C_122 e7K_122 e7P_122 e7G_122 e7Ct_122 e7Kt_122 e7Q_122 e7H_122 := by
  decide +kernel
theorem e7ca_122 : e7cert.CheckAt ⟨122, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_122
def e7Ct_123 : Fin 9 → Mat 9 := ![e7C_54, e7C_159, e7C_223, e7C_122, e7C_125, e7C_122, e7C_223, e7C_159, e7C_235]
def e7Kt_123 : Fin 9 → Fin 9 → ℕ := ![e7K_54, e7K_159, e7K_223, e7K_122, e7K_125, e7K_122, e7K_223, e7K_159, e7K_235]
theorem e7ok_123 : CheckData e7C_123 e7K_123 e7P_123 e7G_123 e7Ct_123 e7Kt_123 e7Q_123 e7H_123 := by
  decide +kernel
theorem e7ca_123 : e7cert.CheckAt ⟨123, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_123
def e7Ct_124 : Fin 9 → Mat 9 := ![e7C_236, e7C_162, e7C_237, e7C_122, e7C_128, e7C_122, e7C_237, e7C_162, e7C_54]
def e7Kt_124 : Fin 9 → Fin 9 → ℕ := ![e7K_236, e7K_162, e7K_237, e7K_122, e7K_128, e7K_122, e7K_237, e7K_162, e7K_54]
theorem e7ok_124 : CheckData e7C_124 e7K_124 e7P_124 e7G_124 e7Ct_124 e7Kt_124 e7Q_124 e7H_124 := by
  decide +kernel
theorem e7ca_124 : e7cert.CheckAt ⟨124, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_124

theorem e7chunk4 : ∀ (i : ℕ) (h : i < 506), 100 ≤ i → i < 125 → e7cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e7ca_100, e7ca_101, e7ca_102, e7ca_103, e7ca_104, e7ca_105, e7ca_106, e7ca_107, e7ca_108, e7ca_109, e7ca_110, e7ca_111, e7ca_112, e7ca_113, e7ca_114, e7ca_115, e7ca_116, e7ca_117, e7ca_118, e7ca_119, e7ca_120, e7ca_121, e7ca_122, e7ca_123, e7ca_124]

end QuiverMutation.COQ3
