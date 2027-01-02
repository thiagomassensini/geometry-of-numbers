# Ação de Hankel por recorrência e projeção do prefixo consumido

Extensão do GoN #356 (1028f71). O módulo substitui o armazenamento da matriz de ação por uma sequência de momentos e dois conjuntos de coeficientes de recorrência. A proposta das direções congeladas permanece a do #354. A referência para precondicionar o prefixo continua usando a fonte completada.

## O que precisa sobreviver

Seja n o tamanho do prefixo anterior (a coluna n+1 é o teste), m o número de direções já consumidas, k=n−m e s o setor. H[a,b]=h[a+b+s], com índices a,b começando em zero. B contém as k linhas de coeficientes das direções de teste retidas. L injeta m coeficientes nas primeiras posições de um vetor de tamanho n. Defina J=LᵀHL.

Para aplicar a ação restante a d usamos

    p = Bᵀd
    z = Hp
    y = J⁻¹ Lᵀz
    Ad = B(z − HLy).

Para m=0 omitimos a projeção. As primeiras m linhas da base arredondada são triangulares com diagonal não nula. Seu espaço é exatamente o dos monômios de grau menor que m. Assim a projeção em coordenadas monomiais dá o mesmo complemento de Schur que eliminar as m linhas antigas. Para a leitura inicial usamos z igual à soma das duas leituras monomiais de cabeça e de retorno. O desconto de energia é (Lᵀz)ᵀy. O quadrado vem depois da síntese.

### Duas recorrências com funções diferentes

1. A referência do #356 arredonda cada coeficiente das colunas normalizadas. As colunas arredondadas em geral deixam de satisfazer a recorrência original. Por isso action.py reproduz a geração pelos pontos médios diádicos na mesma ordem, com o mesmo arredondamento decimal ao final de cada linha. Usa três escalares por grau. Uma passagem sintetiza p, a outra realiza a leitura final.
2. Para o sistema eliminado, as linhas P são mônicas ortogonais da forma completada, com recorrência intervalar do #355 e normas quadradas positivas Dⱼ. Como PJPᵀ=diag(D), acumulamos y=Σⱼ Pⱼᵀ(Pⱼ Lᵀz)/Dⱼ. Aqui são proibidos arredondamentos que alterem a base exata sem inclusão intervalar. Usamos apenas os dados do prefixo. Nenhuma matriz inversa é construída.

A diagonal para a correção provisória e as reservas de linha são recuperadas uma coluna por vez. As cotas usam simetria da forma exata. A ação utiliza O(n) escalares vivos a precisão fixa e O(n²) operações aritméticas por aplicação. Preparação da referência e certificação de todas as margens por varredura custam O(n³) nesta implementação. O lote de validação retém ainda propostas congeladas, tabelas de controle e os dados da fonte. Não há reivindicação de memória linear para todo o programa nem de suficiência de dois escalares de bordo.

## Verificação

Stream.lean importa Border.lean. Os seis resultados tratam da fusão linear, da leitura Hankel, da solução testada e efetiva no espaço eliminado, da deflação e da atualização simultânea do ganho e do resíduo. Injetividade e ortogonalidade são hipóteses explícitas nos lemas de solução. A derivação da recorrência material e os dados Arb não foram formalizados neste módulo.

probe.py usa os 4 cortes, 2 setores e 3 arredondamentos da proposta, referências de 12, 24 e 35 casas e m em {0,⌊n/2⌋} até a ordem 32. Calcula a ação, a diagonal, a reserva, o resíduo inicial e o ganho por conta própria. O CSV histórico fornece apenas o pivô de controle impresso para conferir interseção a cada passo e os dados para comparar a parada final. O teste de sinal usa exclusivamente a nova cota inferior. As 4.392 configurações passaram. Houve 3.558 paradas imediatas, 651 após uma correção, 174 após duas e 9 após três. As contagens e os limites impressos em 16 algarismos coincidiram em todas as linhas. A coincidência da impressão não demonstra igualdade dos intervalos internos.

## Armazenamento e tempo

A ação persistente ocupa 2n−1 momentos, 3n números da referência e 3m números da base de projeção. Comparamos aos k² valores da matriz cheia e aos k(k+1)/2 da representação simétrica. O estado (q,e), os vetores de diagonal e de margem e os temporários são excluídos das três contagens.

| n | m | Cheia | Triangular | Recorrência |
|---:|---:|---:|---:|---:|
| 16 | 0 | 256 | 136 | 79 |
| 16 | 8 | 64 | 36 | 103 |
| 31 | 0 | 961 | 496 | 154 |
| 31 | 15 | 256 | 136 | 199 |

[benchmark.csv](benchmark.csv) registra um ensaio Linux na HEX, setor H, referência de 12 casas e Arb em 3.600 bits. A memória é uma estimativa incremental de RSS de cópias dos escalares em listas, em subprocessos distintos, após 8 cópias de aquecimento e com 80 adicionais. Não mede o pico de RAM nem o compartilhamento nativo do alocador. O tempo por aplicação é a mediana de nove lotes de quatro aplicações a um vetor fixo. Exclui a montagem e depende da máquina. A implementação compacta é mais lenta nos quatro cenários. O ensaio confere a ação sobre todos os vetores canônicos e sobre uma combinação assinada com a forma densa.

Para minimizar o número de escalares persistentes nesta implementação, use a recorrência quando 5n−1+3m < k(k+1)/2 e o triângulo nos demais casos. Para aplicações repetidas com RAM suficiente o produto já montado foi mais rápido. A escolha híbrida é uma recomendação baseada na medição. O teste dos certificados executa sempre a versão por recorrência.

## Reprodução

Com python-flint 0.8.0 e o ambiente Lean 4.32.0 do CSA, nesta pasta

    bash check.sh CAMINHO_CSA
    bash reproduce.sh MOMENTOS_353
    python3 -B bench.py MOMENTOS_353 32

Sem o arquivo de momentos, reproduce.sh chama o gerador histórico. A medição reescreve benchmark.csv e varia entre execuções. A validação matemática permanece finita, sob as estimativas C3 herdadas. O transporte de uma atualização de cutoff ainda exige verificar a ação e as margens para os novos intervalos.
