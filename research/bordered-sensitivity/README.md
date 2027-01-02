# Transporte da sensibilidade e reserva de Schur

Extensão de pesquisa do GoN #347 (9187337). As margens usam a norma euclidiana **nas coordenadas das colunas de teste**. Uma congruência invertível preserva o sinal, mas pode alterar a constante. A normalização da coluna nova importa.

## Atualização por fonte

Para cada defeito k, tome D(r) = D[r,k]. A forma S de ordem n soma p_i q_j D(i+j+s) para i,j<n, com s igual a zero ou um. O teorema `border` dá

    S(n+1) = S(n) + q_n Σ_i p_i D(i+n+s)
                  + p_n Σ_j q_j D(n+j+s) + p_n q_n D(2n+s).

Os índices antigos terminam em n−1. Se as duas colunas forem antigas e estendidas por zero, a sensibilidade é idêntica (`reuse`), desde que D seja compatível no prefixo. Se a referência mudar, esse requisito precisa ser revisto. Para a coluna corrigida z−u, `corrected` conserva os dois cruzamentos. Para atualizar os pares envolvendo a nova coluna é preciso conhecer a parte antiga dessa coluna e os novos valores de D. Só a tabela antiga de sensibilidades não determina esses dados.

`synthesize` e `readout_bound` permitem usar, para cada entrada do bordo v, a cota

    |v| ≤ |referência| + Σ_k |S_k| raio_k + raio_do_resto.

A soma sobre os dois índices do momento precede o módulo. A etapa seguinte usa limites por entrada e pode perder correlação entre entradas diferentes. O limite do resto precisa vir da fonte.

## Critério indutivo

Escreva X = ‖x‖², A = xᵀGx, b = vᵀx e c a diagonal nova. A energia estendida é A + 2bt + ct². Fixe r>0 e m_n = d + r/(n+1). Se A ≥ m_n X, basta verificar

    c ≥ m_(n+1)
    Σ_i u_i² ≤ [r/((n+1)(n+2))] (c − m_(n+1)),    |v_i| ≤ u_i.

De fato, `border_budget` usa Cauchy–Schwarz e `step` completa o quadrado sem inverter G. `reserve`, `propagate` e `invariant` transportam a margem ao longo de uma cadeia compatível. O custo total disponível a partir de n é r/(n+1), por telescopagem. A regra é suficiente e condicional. A prova não estabelece que a fonte satisfaça as duas desigualdades em toda ordem.

## Diagnóstico racional de 7 para 8

`bounds.py` lê as caixas híbridas de #347 em escala 10^60. Para o Gram simétrico antigo usa o mínimo por linha da diagonal inferior menos os módulos máximos fora da diagonal (por 2|xy| ≤ x²+y²). Usa a extremidade inferior para c e a soma dos quadrados dos módulos máximos para o bordo. Comparações com Fraction, decimais apenas para exibição. Escolhemos r=1/1000 e pisos ajustados a esse exemplo.

| Setor | d | Margem antiga inferior | c inferior aproximado | Σ u² aproximada | Fração do limite usada |
|---|---:|---:|---:|---:|---:|
| H | 0,38 | >0,41217 | 0,38062733 | 3,414e−9 | 47,616% |
| K | 0,10 | >0,10025 | 1,04747652 | 2,317e−8 | 0,1761% |

Para 8 → 9 a meta é c ≥ d + 1/10000 e Σ u² ≤ (c − d − 1/10000)/90000. Uma falha pode indicar perda da cota ou escala inadequada. Não implica pivô negativo.

## Reprodução

Na raiz do GoN, execute `bash research/bordered-sensitivity/check.sh CAMINHO_CSA` com o ambiente Lean 4.32.0 e Mathlib compilada do CSA usado no #345. O script verifica os dez resultados abstratos e seus axiomas e roda separadamente o diagnóstico Python. A leitura numérica das caixas não foi formalizada neste módulo. O script depende da disposição das tabelas do #347 e não recompila os certificados históricos.
