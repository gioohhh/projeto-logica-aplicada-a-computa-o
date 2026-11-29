#!/bin/sh
# Gera dist/LogicaLista2 (Linux/macOS)
python3 -m pip install pyinstaller && python3 -m PyInstaller --onefile --name LogicaLista2 --console app.py
echo "Pronto: dist/LogicaLista2"
